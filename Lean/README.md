# 两阶 Ext 消失问题的 Lean 4 形式化

**只检验第 1、2 阶不足以推出 Gorenstein。** [Conclusion.lean](Ext12/Conclusion.lean) 给出 2,596,297 维的交换局部有理数代数，两阶 Ext 均为零，自内射维数为无穷。具体定理为 `Ext12.Explicit.main`，对固定二阶全称式的否定为 `Ext12.Explicit.refutation`。二者均无外加前提。

[Böhmler–Marczinzik §4](https://arxiv.org/pdf/2608.09701#page=13) 的统一有限界若存在，至少为三。本文不决定该界是否存在，也没有解决全正阶交换第一 Tachikawa 猜想。先读 [Mathlib 存在命题](RationalWitness.lean)，再看 [完整类型和公理](../docs/STATEMENT.md)、[本版复验流程](../VERIFICATION.md)和[覆盖表](../FORMALIZATION_MAP.md)。

[Counterexample.lean](Ext12/Counterexample.lean) 还给出以自内射性表述的反例。`Ext12.Explicit.hilbert_function` 计算实际极大理想幂的相邻商。定义、证明与测试的对应关系见[核验说明](VERIFICATION.md)。复查 Lean 本身时需要锁定的外部依赖。上级项目中的 `RESULT_ZH.md` 与 `paper/TwoVanishings/main.tex` 为中文和英文研究稿。

## 定理与证明文件

使用 `Ext12.Explicit` 命名空间。令 `D = params powers`、`A = Pairing.fromCoefficients (coefficients powers)`，`R = (D.tbl A).R`。书写中的 D 是参数记录，典范模称为 `Homology.Canonical ℚ R`。其底层向量空间是 ℚ 线性对偶，环作用由乘法预合成。记号 `D.Vanishes A i` 展开为 Mathlib 在 `ModuleCat R` 上的 `CategoryTheory.Abelian.Ext` 是单元素类型，等价于该群为零。

| 已编译的声明 | 已证明的内容 |
|---|---|
| `Explicit.model` | 指定的有理数表给出有限维交换局部代数，维数 2,596,297，socle 维数 3，环作为自己的模不内射。乘法结合性、极大理想的五次幂为零和剩余域同构见 `LayerRing`、`Local`。 |
| `Homology.vanishings_iff_rowProduct_bijective` | 实际两阶 Ext 同时消失等价于 K ⊗[R] K → J 的双射。K 是自由覆盖的核，J 是行、列都在 K 中的矩阵。单独一阶对应满射，二阶对应单射。 |
| `Explicit.target_dimension` | J 确实分解为三个层，维数 1,048,320、12,249,657、21，合计 13,297,998。 |
| `Explicit.fixed_quartic_rank` | 21 列插值证书给出第四层满射。 |
| `Explicit.triple_rank`、`Explicit.fixed_coverage` | 54 列插值证书与局部列独立性保证第三层可以由块乘积和支撑在 Y 上的修正共同覆盖。 |
| `Explicit.fixed_separate`、`Explicit.fixed_local` | 指定的幂参数逐块给出 2,646 个独立列，且额外坐标空间到每个单块的映射满射。证明使用多项式正根数界，无需展开巨大整数。 |
| `Incidence.quadratic_span_63`、`Columns.Params.m₂_onto` | 代数独立列下二次满射。该条件不适用于固定有理数参数。 |
| `Columns.Params.kerFlip_signs`、`Character.splice` | 二次满射下核的两个符号空间维数为 89,586 与 612,423。在给定单射与覆盖条件下，第三层的商具有同一对维数，并可等变提升。 |
| `Columns.Params.lift_correction`、`actual_onto` | 从明确的块条件构造合适的三次修正，并把分层论证落实到实际非齐次乘积映射。 |
| `Digits.rank_transfer`、`Explicit.fixed_quadratic` | 由多元整系数多项式矩阵的子式比较传递秩。指定幂参数下二次映射满射，核维数 702,009，正负部分分别为 89,586 和 612,423。 |
| `Explicit.Five.five`、`fixed_push3` | 五点插值与坐标循环安排给出有 11,547,648 个独立列的专门取值。将秩传至指定幂参数，逐列核对后得到三次块映射的单射性。 |
| `Explicit.fixed_leading` | 13,297,977 阶线性映射 `D.leading A` 双射。用两个低层的全部坐标测试，通过 `Alter`、`CorrectionPoly`、`SampleAll`、`LeadPoly` 验证整系数矩阵与实际乘法的一致性，清除分母 8。 |
| `Explicit.fixed_first`、`fixed_pi_onto` | 指定有理数表的一阶 Ext 消失，实际行列乘积映射满射，无秩假设。 |
| `Explicit.fixed_lower`、`fixed_second_eq` | 平衡张量积的维数至少为 13,297,998，等号成立当且仅当二阶 Ext 消失。 |
| `Columns.Params.top_tensor` | 直接在非齐次环上证明任一因子在 K 的第四层时，平衡张量为零。 |
| `Columns.Params.tensor_upper` | 用两个有序双线性型的方程组 `system3` 和 `system4` 给出上界。若第四次系统维数小于 1,323，第三层的生成性由该小维数直接推出。 |
| `Explicit.Tests.fixed_third` | 第三次系统解空间至多 11,547,648 维。每对基向量的样本均覆盖全像，且所有块的两个线性投影都联合满射。 |
| `Explicit.Grouped.special_bound`、`fixed_kernel` | 在分组专门点排除仅支撑在一组的解，再由子式比较把核维数上界 21 传回指定列，额外坐标的取值保持固定。 |
| `Explicit.Grouped.gen_bij`、`lift_onto`、`op_eval`、`fourth_done` | 证明 4,667,103 个坐标构成 `Mid` 的对偶基。每对有序型都可表示，真实乘法方程推出坐标方程，因此真实解空间维数至多 21。 |
| `Explicit.fixed_tensor_dimension`、`fixed_second`、`fixed_bijection` | 在指定环上，平衡张量积维数恰为 13,297,998。行列乘积映射双射，二阶 Ext 消失。 |
| `Explicit.socle_four`、`radical_sizes`、`hilbert_function` | 在真实乘法上，socle 等于极大理想的四次幂。各次幂商的维数是 1、583,884、262,080、1,750,329、3，此后为零。 |
| `Homology.infinite_self`、`Explicit.infinite_dimension` | 用简单模的嵌入、短正合列、有限长度归纳和 Baer 判据证明正则模的内射维数为无穷。 |

## 如何检查结论

以 `import Ext12` 导入全部证明。以下命令分别给出定理类型和公理闭包。

```lean
import Ext12
#check Ext12.Explicit.main
#check Ext12.Explicit.refutation
#check Ext12.Explicit.hilbert_function
#print axioms Ext12.Explicit.main
#print axioms Ext12.Explicit.refutation
#check Ext12.Explicit.counterexample
#check Ext12.Explicit.not_two_ext_implication
#print axioms Ext12.Explicit.counterexample
#print axioms Ext12.Explicit.not_two_ext_implication
```

总维数上界的三个加数为 1,323²、11,547,648 和 21，和为 13,297,998。较早出现的 13,297,977 是另一个线性映射的阶数。没有用它替代张量积维数。有关自由覆盖的长正合列和维数移位在 `HomologyExt.lean` 和 `HomologyRows.lean` 中验证，涵盖二阶 Ext 所需的正合性。

较早的条件定理（如 `Explicit.via_fourth`）仍作为引理使用。审计文件先输出多个中间引理的类型，最终结论和依赖列在末尾。本目录的验证范围是指定有理数主反例。其他尺寸、关于更高阶 Ext 的估计及正特征推广仍以单独稿件为准。

## 本地复查

请按[仓库根目录的复现说明](../VERIFICATION.md)准备锁定依赖。以下命令在仓库根目录执行。

```sh
python -B scripts/check_release.py
python -B scripts/verify_lean.py --threads 4
python -B scripts/check_map.py
```

第一条命令仅核对文件。其余两条执行 Lean 验证与论文对应检查。本版沿用[已完成的审计](../AUDIT_SUMMARY.md)，复验前后请区分本地新日志与原有记录。项目原创软件采用 [Apache-2.0](../LICENSE)，原创说明采用 [CC BY 4.0](../LICENSE-CC-BY-4.0)。数学与形式化工作由 GPT 通过 OpenAI Codex 主导，独立人类专家审查仍待进行。见[贡献说明](../AI_DISCLOSURE.md)。
