# 主反例的形式化核验报告

此处说明既有审计的对象与结论。另见 [RationalWitness.lean](RationalWitness.lean) 和 [FreshClosure.lean](FreshClosure.lean)。当前命令与输出以[根目录复验说明](../VERIFICATION.md)为准。

## 1　究竟证明了什么

[Conclusion.lean](Ext12/Conclusion.lean) 的 `Ext12.Explicit.main` 使用 [Explicit.lean](Ext12/Explicit.lean) 固定的有理数代数 $R$。设 $E=\operatorname{Hom}_{\mathbb Q}(R,\mathbb Q)$，作用为 $(r f)(x)=f(rx)$。定理给出

\[
\begin{gathered}
R\text{ 是交换 Artin 局部代数},\quad \dim_{\mathbb Q}R=2\,596\,297,\quad R/\mathfrak m\simeq\mathbb Q,\\
\mathfrak m^5=0,\qquad \operatorname{Soc}R=\mathfrak m^4,\qquad
\dim_{\mathbb Q}\operatorname{Soc}R=3,\\
\operatorname{Ext}^1_R(E,R)=\operatorname{Ext}^2_R(E,R)=0,\qquad
\operatorname{injdim}_R R=\infty.
\end{gathered}
\]

交换环、单位元和代数结构由 [LayerRing.lean](Ext12/LayerRing.lean) 的类型实例实现。上式外还证明了 $R$ 作为自身的模不内射。所有这些性质针对同一个显式 $R$。`Ext12.Explicit.refutation` 直接否定了“前两阶同时消失蕴含自内射维数有限”这一全称命题。取第一层类型宇宙中的有理数例子已足以否定任意域上的断言。

## 2　定义对照和边界

| 数学对象 | 定义、检查方式 |
|---|---|
| 典范模 | [HomologyCanonical.lean](Ext12/HomologyCanonical.lean) 中 `Canonical` 的底层是线性对偶。`equiv_smul` 对任意 $r,f,x$ 证明预合成公式。独立的类型名称区分了值域和定义域上的标量作用。 |
| 消失 | `CategoryTheory.Abelian.Ext` 取在 `ModuleCat R` 上。用 `Subsingleton` 表达 Ext 群至多有一个元素。群中有零元，因此等价于零群。 |
| 非 Gorenstein | [Infinite.lean](Ext12/Infinite.lean) 和 [Conclusion.lean](Ext12/Conclusion.lean) 给出 Mathlib 内射维数等于 $\top$ 的结论。无需把“socle 维数为三”当作未经验证的非 Gorenstein 判据。 |
| 极大理想 | [Local.lean](Ext12/Local.lean) 的单位判据是常数坐标非零。极大理想正是常数投影的核，商的环同构给出剩余域。 |
| socle 与 Hilbert 函数 | [Socle.lean](Ext12/Socle.lean) 使用极大理想的零化子。[Tails.lean](Ext12/Tails.lean) 的 `power` 取真实理想幂并限制标量，`hilbert` 计算相邻幂的商空间维数。 |

[Hilbert.lean](Ext12/Hilbert.lean) 给出下列核对数据。次数 0 处取 $\mathfrak m^0=R$。

| $i$ | 0 | 1 | 2 | 3 | 4 | $\ge5$ |
|---|---:|---:|---:|---:|---:|---:|
| $\dim_{\mathbb Q}\mathfrak m^i$ | 2,596,297 | 2,596,296 | 2,012,412 | 1,750,332 | 3 | 0 |
| $\dim_{\mathbb Q}(\mathfrak m^i/\mathfrak m^{i+1})$ | 1 | 583,884 | 262,080 | 1,750,329 | 3 | 0 |

[Powers.lean](Ext12/Powers.lean) 先把第二层的向量提升至平方理想，允许出现第三层误差。第三层提升允许出现第四层误差。得到所有第四层向量后，从高层逐一消去误差。由此验证非齐次乘法下的理想幂。

## 3　证明中容易混淆的四处

### 3.1　第二阶 Ext 的正合性

令 $F=R^3\twoheadrightarrow E$ 为已验证满射的自由模表示，$K$ 为核，$J\subset R^{3\times 3}$ 为各行各列都属于 $K$ 的矩阵空间。取

\[
  \pi:K\otimes_R K\longrightarrow J,\qquad
  x\otimes y\longmapsto(x_i y_j)_{i,j}.
\]

[HomologyExt.lean](Ext12/HomologyExt.lean) 从短正合列的 Ext 长正合列证明维数移位，包括连接映射前后的正合性。[HomologyRows.lean](Ext12/HomologyRows.lean) 证明一阶消失等价于 $\pi$ 满射，二阶消失等价于 $\pi$ 单射。这里验证的是实际的第二阶导出函子，完全避开了截短自由分解带来的边界问题。

### 3.2　从专门点转到指定表

置 $N=2\,596\,297$，$M=N^4$。按 [Explicit.lean](Ext12/Explicit.lean) 的三个下标区间给全部参数编号，依次取

\[
 a_i=(10^{80M})^{(2M+1)^i},\qquad i\ge0.
\]

[Digits.lean](Ext12/Digits.lean) 和 [Minors.lean](Ext12/Minors.lean) 用整系数多项式控制非零子式。单个条目的总次数至多 2，系数绝对值之和至多 $10^{41}$。对秩不超过 $M$ 的专门点，取相应阶的非零子式，进位制编码区分其单项式，大底数保证非零取值。因而指定参数处秩至少等于该专门点处的秩。对同一固定源空间，核维数的不等号方向相反。各次实际使用的矩阵与相应线性映射分别核对。

[First.lean](Ext12/First.lean) 的第一阶结论已针对指定的修正系数成立。这里用到的 13,297,977 阶映射只是证明满射的一个中间步骤。

### 3.3　实际平衡张量积的上界

[TopTensor.lean](Ext12/TopTensor.lean)、[Capture.lean](Ext12/Capture.lean) 和 [Upper.lean](Ext12/Upper.lean) 直接在 $R$ 上处理 $K\otimes_R K$ 的对偶。含最高层因子的张量为零。先记录第四次的两组有序型，限制到它们的核后再记录第三次的两组有序型，此时扰动项消失。余下由第一层向量的两个输入决定。上界为

\[
 \dim(K\otimes_R K)\ \le\ 21 + 11\,547\,648 + 1\,323^2
 =13\,297\,998.
\]

第三次估计见 [SampleRange.lean](Ext12/SampleRange.lean)。第四次估计中，[FourthRank.lean](Ext12/FourthRank.lean) 先对固定的坐标方程组证明上界 21。[MidBasis.lean](Ext12/MidBasis.lean) 证明 4,667,103 个坐标确为对偶基。[Forms.lean](Ext12/Forms.lean) 提供每一对型的坐标表示。[MidAction.lean](Ext12/MidAction.lean) 验证单个块的乘法公式。[Fourth.lean](Ext12/Fourth.lean) 由平衡恒等式和块配对的非退化性推出坐标方程，故实际解空间包含在坐标解空间的线性像中。这个包含方向就足以给出上界。

另一方面 $\dim J=13\,297\,998$。已证满射给出反向不等式。[Counterexample.lean](Ext12/Counterexample.lean) 夹出等式并给出双射和两阶消失。

### 3.4　内射维数

[Local.lean](Ext12/Local.lean) 通过不能延拓的映射排除自内射。设自内射维数至多 $n+1$。每个简单模同构于剩余域，可借助非零 socle 元嵌入 $R$。维数移位推出以简单模为第一变元、以 $R$ 为第二变元的第 $n+1$ 阶 Ext 消失。对有限长度作归纳，将此结论推广到全部 $R/I$。Mathlib 中高阶 Baer 判据随即将上界降至 $n$。迭代便得到自内射，矛盾。这里不使用关于 $E$ 的更高阶消失假设。

## 4　核验步骤与可复查证据

[审计摘要](../AUDIT_SUMMARY.md)记录了对相同源码完成的验证。115 个模块均已构建和重放。[Audit.lean](Audit.lean) 遍历项目声明及其传递依赖。2,662 个声明中有 1,910 个定理条目，计数包括编译器生成的辅助声明。允许的基础公理为 `propext`、`Classical.choice` 和 `Quot.sound`。六项关键结论检查了是否为无外加前提的封闭定理。中间引理所需的假设仍需结合最终证明项阅读。

[核心输入哈希](../audit/manifests/core.sha256)与[另两个入口的哈希](../audit/manifests/entrypoints.sha256)可在本版离线复核。发布整理阶段未重复执行高成本内核重放。复验用同一版本的 Lean，并复用锁定的外部依赖缓存。模块重放没有重放全部 Mathlib。

## 5　程序核对与数学证明的分工

- [插值复算](tools/check_interpolation.py) 在单独目录按有理数消元重新生成两份整数证书，按 UTF-8 和 LF 逐字节核对。执行后在本地生成 `reports/interpolation.txt`。两个证书的正确性由 Lean 内核归约验证。Python 生成器只用于复算。
- [查表核对](tools/table_check.cjs) 对原研究稿默认的 63 块版本检查基向量个数、三个参数区间的端点、幂底数、所有 45,760 个三次单项式下标、2,016 个二次乘法位置和 135 个修正项位置，并核对相应的 2,151 个对偶作用位置。覆盖首末参数位置的例子，也含重复指标。运行输出包括[查表源码](../experiments/quartic_table.js)的 SHA-256。
- 该 JS 检查对照了从 Lean 定义另行写出的整数公式，未在 Lean 中证明 JS 实现与数学定义对每一个输入相同。正式结论只依赖 Lean 定义。巨大幂保留为精确数学表达式，证明不需要构造全尺寸矩阵的逐项数值展开。

## 6　用 Mathlib 的原始定义核对命题

阅读 [RationalWitness.lean](RationalWitness.lean) 与[完整类型](../docs/STATEMENT.md)。在 `Lean/` 完成库构建后执行 `lake env lean RationalWitness.lean`。该入口直接陈述非平凡性、线性对偶的作用、两阶 Ext 的非空性和每个元素为零，并排除有限自内射维数。证明调用已审计的主定理。

## 7　结论的边界

目标是给出一个实际的非 Gorenstein 交换局部代数，同时满足第一和第二阶消失。此目标由有理数主例完成。本文档不认证其他形状的反例、任意特征的推广、第三阶及以上的数值下界，也不解决所有正阶消失的交换 Tachikawa 问题。内核重放不等同于外部同行评议或数学优先权认定。
