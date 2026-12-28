import Ext12
import Lean.Replay
import Lean.Util.FoldConsts
open Lean Elab Command

/- Reviewer check. Traverse bodies and types directly, without the stored
   collectAxioms results, including constructors and mutual inductive blocks.
   Replay only this dependency closure into an empty kernel environment. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut todo := #[``String.ofList, ``Char.ofNat, ``Eq, ``Quot]
  let mut roots := 0
  let mut mods := 0
  let mut skipped : Array Name := #[]
  for modName in env.header.moduleNames, m in env.header.moduleData do
    if (`Ext12).isPrefixOf modName then
      mods := mods + 1
      for n in m.constNames do
        let some src := env.find? n | throwError "unreadable project entry: {n}"
        if src.isUnsafe || src.isPartial then
          skipped := skipped.push n
        else
          todo := todo.push n
          roots := roots + 1
  IO.println s!"Nonlogical project entries (excluded as roots only): {skipped}"
  -- Still reject unsafe / partial constants if reachable from a logical root.
  unless mods == 115 && roots == 2660 && skipped.size == 2 &&
      skipped.contains `Ext12.Grid.dot._unsafe_rec && skipped.contains `Ext12.Grid.checkTo._unsafe_rec do throwError "unexpected coverage"
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut axs : Array Name := #[]
  let mut thms := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if decls.contains n then continue
    let some ci := env.find? n | throwError "missing {n}"
    if ci.isUnsafe || ci.isPartial then throwError "unsafe or partial {n}"
    match ci with
    | .axiomInfo _ =>
      axs := axs.push n
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throwError "unapproved axiom {n}"
    | .inductInfo val =>
      for i in val.all do todo := todo.push i
    | .thmInfo _ => thms := thms + 1
    | _ => pure ()
    decls := decls.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      if !decls.contains dep then todo := todo.push dep
  IO.println s!"Ext12 modules={mods} safe root entries={roots}"
  IO.println s!"closure constants={decls.size} theorems={thms} axioms={axs} unsafe=0 partial=0"
  let fresh ← Lean.mkEmptyEnvironment
  let checked ← fresh.toKernelEnv.replay decls
  for (n,ci) in decls do
    let some ci' := checked.find? n | throwError "absent after replay: {n}"
    unless ci.type == ci'.type do throwError "changed type: {n}"
  for n in [``Ext12.Explicit.main, ``Ext12.Explicit.refutation, ``Ext12.Explicit.hilbert_function] do
    let some (.thmInfo th) := checked.find? n | throwError "not a theorem: {n}"
    if th.type.isForall then throwError "outer binder: {n}"
    IO.println s!"VERIFIED {n}"
  IO.println "FRESH_CLOSURE_OK"
