# 两阶 Ext 同时消失的非 Gorenstein 交换局部代数

[![Verify the rational example](https://github.com/Augenstern-Lab/ext-vanishing-counterexample/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Augenstern-Lab/ext-vanishing-counterexample/actions/workflows/verify.yml)
[![Lean 4.37.1](https://img.shields.io/badge/Lean-4.37.1-5B5BD6)](Lean/lean-toolchain)
[![Latest release](https://img.shields.io/github/v/release/Augenstern-Lab/ext-vanishing-counterexample)](https://github.com/Augenstern-Lab/ext-vanishing-counterexample/releases/latest)
[![Code under Apache-2.0](https://img.shields.io/badge/Code-Apache--2.0-blue)](LICENSE)
[![Docs under CC BY 4.0](https://img.shields.io/badge/Docs-CC%20BY%204.0-green)](LICENSE-CC-BY-4.0)
[![Citation in CFF format](https://img.shields.io/badge/Citation-CFF-8A2BE2)](CITATION.cff)

**Independent AI Mathematics Research Project · v0.1.0**  
Augenstern · Experiment Organizer & Project Maintainer · 联系渠道为 GitHub Issues

[英文首页](README.md) · [中文论文](paper/Chinese_proof.pdf) · [中文源码](paper/Chinese_proof.tex) · [中文长说明](RESULT_ZH.md) · [英文论文](paper/TwoVanishings/main.pdf) · [英文源码](paper/TwoVanishings/main.tex) · [特征二附稿](paper/characteristic_two.pdf)

## 问题和结论

[Böhmler–Marczinzik 原文 §4，第 13 页](https://arxiv.org/pdf/2608.09701#page=13)的第一项统一有限消失界猜想问是否存在统一的整数 $n\ge1$，使所有域上的有限维交换局部代数，只要从典范模到正则模的第 1 至第 $n$ 阶 Ext 全部为零，就必为 Gorenstein。他们另问 $n=2$ 是否足够。

**固定二阶问题的答案是否定的。** 取一个维数为 $2\,596\,297$、剩余域为 $\mathbb Q$ 的交换局部有理数代数 $R$。令 $E=D(R)=\operatorname{Hom}_{\mathbb Q}(R,\mathbb Q)$，作用为 $(a\lambda)(x)=\lambda(ax)$。则

$$
\operatorname{Ext}^1_R(E,R)=\operatorname{Ext}^2_R(E,R)=0,\qquad
\operatorname{injdim}_R R=\infty.
$$

此环非 Gorenstein。其极大理想满足 $\mathfrak m^5=0$，$\operatorname{Soc}R=\mathfrak m^4$ 的维数为三，Hilbert 函数为 $(1,583884,262080,1750329,3)$。因此上述统一有限界若存在，至少为三。本文没有判定统一界是否存在、三阶是否足够，也没有解决全体正阶消失的交换第一 Tachikawa 猜想。

取 $R^3\to E$ 的核 $K$。对两个核向量 $x,y\in K$，取其外积 $xy^{\mathsf{T}}=(x_i y_j)_{ij}$，得到一个行、列均属于 $K$ 的矩阵。四次块决定首项，三次修正补齐两种翻转分量的缺额，给出满射。实际平衡张量积 $K\otimes_R K$ 的维数上界恰等于目标维数 $13\,297\,998$，从而得到单射。整系数子式把需要的秩传给指定的有理数幂值。

## 贡献与审查状态

Augenstern 发起并协调实验，负责项目维护与发布。GPT 通过 OpenAI Codex 主导数学探索、反例构造、证明推导、主例的 Lean 形式化和论文起草。独立的 Codex 会话承担数学复核、形式化审计、论文修订和发布准备。组织者尚未独立掌握或逐步核验全部论证。AI 审计不构成人类同行评议，独立人类专家审查仍待进行。本项目不代表 OpenAI，也未获其官方背书。联系渠道为 GitHub Issues。 详见[贡献说明](AI_DISCLOSURE.md)。本项目不主张全球首次发现。[引用信息](CITATION.cff)以软件项目名记录该版本。引用论文时请列出论文题名、项目名和版本，并注明组织者的实际角色。

## 阅读与复核

先看[最终定理](Lean/Ext12/Conclusion.lean)和[独立陈述](Lean/RationalWitness.lean)。后者使用 Mathlib 对象直接表达存在性，证明依赖前者。完整类型、实例及公理见[说明](docs/STATEMENT.md)。本版复核了源码哈希，沿用此前对相同 Lean 输入的构建、公理检查和内核重放结果，详见[审计摘要](AUDIT_SUMMARY.md)。

针对 v0.1.0（提交 `60e8807`）的[首次 GitHub Actions 验证](https://github.com/Augenstern-Lab/ext-vanishing-counterexample/actions/runs/52285772934)已通过，涵盖 Lean 证明检查、内核重放和有限计算。

在仓库根目录用 Python 3.10 或更新版本运行第一条命令即可离线检查文件。其余步骤需要 Git、elan 与锁定依赖。首次获取依赖需要网络。

```sh
python -B scripts/check_release.py
cd Lean
lake exe cache get
cd ..
python -B scripts/verify_lean.py --threads 4
python -B scripts/check_map.py
```

[复现说明](VERIFICATION.md)列出逐条检查、数值复算及重新排版的方法。[对应表](FORMALIZATION_MAP.md)逐条区分完整形式化、部分形式化、文字证明、数值证据和待解决问题。指定有理数主例的两阶消失及无穷自内射维数已形式化。高阶非零、第三阶下界、最小 Loewy 长度、任意型数、缩小版和特征二附稿仍依赖文字论证。中文稿为压缩说明，缩小版完整证明见英文附录 A。

## 许可

- 项目原创 Lean、Python、JavaScript 程序、构建与自动化代码采用 [Apache License 2.0](LICENSE)，另见[官方全文](https://www.apache.org/licenses/LICENSE-2.0)。
- 论文 PDF、LaTeX 源码、README、数学说明和其他原创研究文档采用[知识共享署名 4.0 国际许可](LICENSE-CC-BY-4.0)，另见 [CC BY 4.0 官方全文](https://creativecommons.org/licenses/by/4.0/legalcode.en)。

两者均允许在各自条款下商用、修改和再分发。许可限于本项目有权授予的权利。此处不预断纯 AI 生成材料是否享有著作权，也不限制对不受保护的事实和数学思想的使用。使用文档时请注明项目名 *ext-vanishing-counterexample*、版本 v0.1.0、Augenstern 的组织与维护角色，保留[许可链接](https://creativecommons.org/licenses/by/4.0/)，说明改动，并在可行时附上来源链接。数据、代码片段、字体和第三方材料的具体范围见[第三方声明](THIRD_PARTY_NOTICES.md)。
