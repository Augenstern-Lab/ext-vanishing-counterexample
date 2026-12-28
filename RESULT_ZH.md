# 两阶 Ext 同时消失的非 Gorenstein 交换局部代数

## 结论与范围

本文回答固定的二阶问题。令 $R$ 为非零含幺的有限维交换局部 $\mathbb Q$-代数，$\mathfrak m$ 为其极大理想，$D(R)=\operatorname{Hom}_{\mathbb Q}(R,\mathbb Q)$，$E=D(R)$，$(a\lambda)(x)=\lambda(ax)$。下述构造给出这样的 $R$，且 $R/\mathfrak m\simeq\mathbb Q$ 为 $\mathbb Q$-代数同构。记型数为 socle 在剩余域上的维数，Hilbert 函数为各商 $\mathfrak m^i/\mathfrak m^{i+1}$ 在剩余域上的维数，$\mathfrak m^0=R$。主例满足 $\mathfrak m^5=0$ 且
$$
 \dim_{\mathbb Q}R=2\,596\,297,\qquad
 H_R=(1,583884,262080,1750329,3),\qquad
 \operatorname{Soc}R=\mathfrak m^4\simeq \mathbb Q^3 .
$$
以正则模为第二变元，有
$$
 \operatorname{Ext}^1_R(E,R)=\operatorname{Ext}^2_R(E,R)=0,\qquad
 \operatorname{injdim}_R R=\infty .
$$
因此 $R$ 非 Gorenstein。另由第七节的文字论证得
$\dim_{\mathbb Q}\operatorname{Ext}^3_R(E,R)\ge1\,014\,439\,130\,292$。

因此 [Böhmler–Marczinzik §4](https://arxiv.org/pdf/2608.09701#page=13) 所问的第一项统一有限消失界若存在，至少为三。这里 Gorenstein 指正则模的内射维数有限。原问题问是否存在一个整数 $n\ge1$，对每个域 $k$ 及其上每个有限维交换局部代数 $S$，从所有 $1\le i\le n$ 的 $\operatorname{Ext}^i_S(\operatorname{Hom}_k(S,k),S)=0$ 推出 $S$ 为 Gorenstein。本例排除 $n=2$，也排除 $n=1$。它不判定这样的统一界是否存在，不判定三阶是否足够，也不解决全体正阶消失的交换第一 Tachikawa 猜想。

主证明使用明确的多项式乘法表。先用代数独立的参数证明结论，最后给出每一个参数的具体正整数取值。英文稿见 [paper/TwoVanishings/main.tex](paper/TwoVanishings/main.tex)。本稿是中文压缩说明。附录中两个缩小版的完整证明见英文附录 A。

形式化覆盖限于指定有理数表的主结论和相应的独立定理。第三阶下界、所有更高阶非零、改变修正项、缩小版、一般型数、跨特征结论和附节的 bar 复核均需阅读相应文字证明。英文定理 1.2 的无限域版本假设特征不为二、剩余域等于底域。奇特征有限域版本允许有限剩余域扩张，见第十一节。

## 一　检查两阶的同一个映射

设 $F\twoheadrightarrow E$ 为极小自由覆盖，$K$ 为其核。把 $K\otimes_R F$ 与 $F\otimes_R K$ 看成 $F\otimes_R F$ 中的子模，并记交集为 $J$。选定基后，$J$ 恰由每行每列均属于 $K$ 的矩阵构成。存在正合列
$$
0\to\operatorname{Tor}_2^R(E,E)\to K\otimes_R K
 \xrightarrow{\pi} J\to\operatorname{Tor}_1^R(E,E)\to0 .
$$
左核是 $K\otimes_R K\to K\otimes_R F$ 的核，由长正合列及维移即得。右端来自 $K\otimes_R F\to K\otimes_R E$，该映射下 $K\otimes_R E\to F\otimes_R E$ 的核的原像恰为 $J$。由 $D(E)=R$ 和自由分解上的张量–Hom 伴随，
$\operatorname{Ext}^i_R(E,R)\cong D\operatorname{Tor}_i^R(E,E)$。所以要证明 $\pi$ 是同构。

型数二时任意两列的行列式杀掉忠实模 $E$，故为零。不同极小生成元的交替张量非零且落入左核。由于 $K$ 与 $R$ 等长并被非零 socle 所杀，$K$ 不能循环。这一障碍见 [Huneke–Şega–Vraciu §6](https://arxiv.org/pdf/1409.1141#page=17)。下面取刚好能避开该障碍的型数三。

## 二　三维插值

以下 $D$ 表示对当前底域的线性对偶，未加下标的张量积均在当前底域 $k$ 上取，初始可取有理数域，随后加入有限多个独立超越元。令 $W=k^3$，标准基 $e_i$，对偶基 $\epsilon_i$。对 $1\le j\le 63$ 取
$$
 \alpha_j=(1,j,j^5)\in W^\vee,\qquad L_j=\ker\alpha_j ,
$$
其基依次取 $l_{j1}=(-j,1,0),l_{j2}=(-j^5,0,1)$。

记 $\mathcal D_a=\operatorname{Hom}(W^{\otimes a},W)$，$\mathcal T_a$ 为形如
$\sum_{i=1}^a x_i g_i(x_1,\ldots,\widehat{x_i},\ldots,x_a)$
的多线性映射，$\mathcal E_a=\mathcal D_a/\mathcal T_a$。在第 $j$ 点的取值指
$[F]\mapsto \alpha_jF|_{L_j^{\otimes a}}$。

**插值引理。** 当 $a=0,1,2,3$ 时，任取 21 个点即可把 $\mathcal E_a$ 单射到各点取值空间之和，四个维数依次为 $3,8,21,54$。交换两个输入，$\mathcal E_2$ 的正负部分维数为 $15,6$。对 $a=0,1$ 分别任取三个、四个点就有单射。对 $a=2$ 任取不超过五个点，取值映射是满射。

**证明。** 把 $\alpha=(1,x,y)$ 代入，在 $(-x,1,0),(-y,0,1)$ 组成的基上测试，得到总次数不超过四的二元多项式。代入 $(x,y)=(t,t^5)$ 后单项式对应不同的幂，次数至多 20。若 21 个点全为零，则原多项式恒零，进而在所有射影点都为零。于是 $F$ 的值总属于输入向量张成的空间。

给输入添独立变量至三个，应用克拉默法则。任意分子的行列式在三个向量线性相关时为零，故被三阶通用行列式整除。这里可以扩张到代数闭包，奇异矩阵集合是 $3\times2$ 与 $2\times3$ 矩阵乘法的像，因而不可约，行列式对每个变元至多一次。比较多重次数，所得系数必为其余原始输入的多线性型，添入的变量对应系数为零。这正给出 $\mathcal T_a$，且分解唯一。维数公式随即得到。

正数上 $t^5$ 严格凸，任意三点不共线。若一个对偶线性变换使四个一般位置点都是特征线，则只能是标量，故单射断言成立。现在从五点中指定一点 $j$，另四点记为 $p_1,p_2,q_1,q_2$。对 $r,t\in\{1,2\}$，由三点线性独立可选 $w$ 满足 $\alpha_j(w)=1,\ \alpha_{p_{3-r}}(w)=\alpha_{q_{3-t}}(w)=0$。则 $F(x,x')=\alpha_{p_r}(x)\alpha_{q_t}(x')w$ 在另四点取值全零。每对协向量限制在 $L_j$ 上都成一组基，所以在第 $j$ 点的四个值构成 $(L_j^\vee)^{\otimes2}$ 的基。少于五点时再作投影即可。证毕。

## 三　基本空间与秩条件

固定
$$
\begin{array}{c|r@{\qquad}c|r}
 N&63&s&64\\
 b&1323&d=s+\binom{s+2}3&45824\\
 e=b(b+1)/3&583884&y=e-3b&579915\\
 H=b^2&1750329&f=Ns(s+1)&262080\\
 D_0=Nd&2886912&D_0-f=b(3b-1)/2&2624832 .
\end{array}
$$
每个 $j$ 取 $X_j=k^s,\ Z_j=\operatorname{Sym}^3 X_j^\vee$，将后者视为对称三线性型空间。令
$$
 T_j=X_j\oplus Z_j,\quad P_j=\operatorname{Sym}^2X_j\oplus(\operatorname{Sym}^2X_j)^\vee,\quad
 T=\bigoplus_jT_j,\quad P=\bigoplus_jP_j.
$$
$P_j$ 上取双曲配对 $\langle (a,\phi),(a',\phi')\rangle=\phi(a')+\phi'(a)$。定义
$$
 \mu_j((x,z),(x',z'))=(xx',\,z(x',-,-)+z'(x,-,-)).
$$
该双线性映射的像张满 $P_j$，没有非零公共零向量，且
$\langle\mu_j(a,b'),\mu_j(c,d')\rangle$ 关于四个输入全对称。记 $\mu$ 为逐块直和。

取 $U=k^b,\ Y=k^y$ 及矩阵元全体代数独立的线性映射
$u_j:U\to T_j\otimes L_j,\ \eta_j:Y\to T_j$。将 $u_j(v)$ 写成
$\sum_h u_{jh}(v)\otimes l_{jh}$，其中 $u_{jh}(v)=(x_{jh}(v),z_{jh}(v))$。
令 $Q_0=U\otimes W^\vee,\ Q=Q_0\oplus Y$。记 $q_i(v)=v\otimes\epsilon_i$。将 $Q$ 映到 $T$，使得 $u(v)=(u_j(v))_j$ 等于 $\sum_i q_i(v)\otimes e_i$，在 $Y$ 上用 $(\eta_j)_j$。这是嵌入，因为在每个 $T_j$ 内 $U$ 的一组基所给的 $2b$ 个向量相互独立，故 $Q_0$ 上关系的系数必须在所有 $L_j$ 上为零，而 $Y$ 又独立地一般选取。记这 $2b$ 个向量张成的空间为 $A_j$。$Q$ 投影至任一 $T_j$ 满射，且 $U\to X_j^2$ 在每个固定 $j$ 上满射。

定义 $a:W\otimes Q\to T$，$a(w,q)_j=\alpha_j(w)q_j$。置 $B^\vee=\operatorname{im}a$，$B=(B^\vee)^\vee$。记
$$
 \rho_i:B^\vee\otimes(W^\vee)^{\otimes i}
  \longrightarrow\bigoplus_j T_j\otimes(L_j^\vee)^{\otimes i}
$$
为各分量的限制，$\mathcal C=\operatorname{im}\rho_1$。有下列事实。

1. 交换因子后 $\ker a=u(U)$，$\dim B=H$。
2. $\dim\mathcal C=3H-e$，其中没有非零元仅支撑在至多九个块上。$\mathcal C$ 与 $\bigoplus A_j\otimes L_j^\vee$ 的交只来自 $a(W,Q_0)\otimes W^\vee$。
3. $\rho_2$ 满射。设 $\mathcal L$ 是 $Q\otimes\mathcal T_2$ 沿 $a$ 所得的像。沿 $a$ 提升再作投影给出保持正负对称性的单射
$$
 (\ker\rho_2)/\mathcal L\hookrightarrow Y\otimes\mathcal E_2 .
$$

**证明。** 统一考察 $Q\otimes\mathcal E_i$ 在各块的取值 $q_j\otimes\alpha_jF|_{L_j^{\otimes i}}$。在 $Q_0$ 上，由每个块的 $2b$ 个坐标向量独立，对 $U$ 的每一个基向量，恰好相当于多一个 $W^\vee$ 输入也限制到 $L_j$。插值引理表明，除了已经除去的 $i$ 个输入的部分，核只剩这额外一个输入对应的部分，即 $u(U)\otimes(W^\vee)^{\otimes i}$ 的像。故秩为 $b(3\dim\mathcal E_i-3^i)$。删掉任意九块仍成立。

当 $i=0,1$ 时，先在各块模去 $A_j$，再删九块，$Y$ 部分仍单射。为证此点，可把 $Y\to T_j/A_j$ 的坐标行逐个专门取为 $Y$ 的坐标泛函，跨块从 $1$ 到 $y$ 循环。每块内无重复，每个编号至少出现四次，因为
$(63-9)(d-2b)=2331612>4y=2319660$。逐个编号使用插值引理。这样就与 $Q_0$ 部分分离，得到前两条，所用维数等式为 $8b+3y=H$，$21b+8y=3H-e$。

当 $i=2$ 时，在未投影的各块对 $Y$ 的坐标行作同样的循环安排。$D_0=2886912\le5y=2899575$，故每个编号最多出现五次，插值引理保证满射。这些专门取值分别用来证明多项式子式非零，通用参数上所有条件同时成立。最后，提升的不唯一性仅来自 $u(U)$，投影至 $Y$ 时消失。若提升在 $Y\otimes\mathcal E_2$ 上为零，可减去 $\mathcal T_2$ 部分使之支撑在 $Q_0$，由刚才的核计算，其余项沿 $a$ 的像也为零模 $\mathcal L$。证毕。

## 四　决定二次乘积的满射

映射
$$
 m_2:U^{\otimes 2}\longrightarrow\bigoplus_j P_j\otimes L_j^{\otimes 2},
 \qquad v\otimes v'\mapsto(\mu_j(u_j(v),u_j(v')))_j
$$
是满射，这里保留两个 $L_j$ 因子的原有次序。

若否，可选非零纯对称或纯交替泛函 $\xi$ 消去像。它在 $M=\bigoplus T_j\otimes L_j$ 上给出秩 $r>0$ 的相同对称性的双线性型，$u$ 的 $b$ 个通用列对该型两两正交。其参数的超越次数至多 $\min(3f,2sr)$。前者是较大的目标特征空间维数。对后者逐块计数。若用到了 $P_j$ 的第二个分量，则某个混合子矩阵 $X_j\to Z_j^\vee$ 是乘一个非零二次式，秩为 $s$。因 $Z,Z$ 子矩阵为零，该块秩至少 $2s$，足以覆盖全部 $3s(s+1)\le4s^2$ 个参数。否则仅为 $2s$ 阶对称或交替矩阵，若秩为 $r_j$，则由 $r_j$ 个独立列恢复全矩阵，用至多 $2sr_j$ 个参数。各块秩相加即得。

在 $\mathbb Q(\xi)$ 上模掉根空间。若通用列在所得 $r$ 维空间中张成 $a\le\min(b,r/2)$ 维全迷向空间，依次选出 $a$ 个独立列，每次要与之前的列正交，其余列是线性组合。因此全部坐标的超越次数相对自由选择至少损失
$$
 (b-a)(r-a)+a(a-1)/2.
$$
该式在允许区间内递减。当 $r\ge2b$ 时下界为 $\binom b2=874503>3f=786240$，当 $r<2b$ 时下界为 $(b-1)r/4>2sr$。两种情形均超过加入 $\xi$ 可能带来的超越次数，矛盾。

## 五　完整乘法表和局部性

取一般的 $W^\vee$ 值对称三线性型 $t$，只在 $Q_0,Q_0,Y$ 的排列上允许非零，并要求
$$
 \sum_{i=1}^3 t_{e_i}(q_i(v),x,x')=0 .
$$
这里 $t_w$ 表示在 $w$ 处取值。其余系数在此线性空间中独立选取，第八节给出确定取值。由 $\ker a=u(U)$ 可以定义
$$
 \delta(q,q')(a(w,x))=t_w(q,q',x).
$$
取向量空间 $R=k\oplus Q\oplus P\oplus B\oplus W^\vee$，各项依次称为第零至第四层。第一项包含单位，以下规则作交换、双线性延拓，其他正层乘积皆为零。
$$
\begin{aligned}
 qq'&=\mu(q,q')+\delta(q,q'),\\
 (qp)(c)&=\sum_j\langle p_j,\mu_j(q_j,c_j)\rangle\quad(c\in B^\vee),\\
 pp'&=\sum_j \alpha_j\langle p_j,p'_j\rangle,\\
 (q\beta)(w)&=\beta(a(w,q))\quad(\beta\in B).
\end{aligned}
$$
三个 $Q$ 因子的结合律来自四线性配对与 $t$ 的全对称性。两个 $Q$ 因子和一个 $P$ 因子的结合律来自 $a(w,q)_j=\alpha_j(w)q_j$。其余正层三重乘积皆为零。

正层之和构成幂零极大理想 $\mathfrak m$，商域是 $k$。由 $m_2$ 满射，$QQ$ 的第二层部分张满 $P$。又 $Q\to T_j$ 满，$\mu_j$ 无公共根，故 $QP$ 张满 $B$，而 $PP$ 张满 $W^\vee$。逐层提升得 $\mathfrak m^i$ 恰为从第 $i$ 层起的各层之和。对 socle 中元素先乘 $B$，由 $a(e_1,q)=q$ 知 $Q$ 分量为零。再依次乘 $P,Q$，由配对非退化和 $B^\vee=\operatorname{im}a$ 知 $P,B$ 分量皆为零。故 socle 恰为 $W^\vee$，型数三，非 Gorenstein。

对偶模 $E$ 的作用是 $(x\lambda)(r)=\lambda(xr)$。取 $\lambda_w$ 为只读取第四层在 $w$ 处值的泛函。由 $D(E/\mathfrak mE)=\operatorname{Soc}R$，$F=R\otimes W\to E$ 给出极小覆盖。二元乘法的第四层不受 $\delta$ 影响，故其核 $K$ 在向量空间上分成
$$
 K_1=u(U),\quad K_2=\bigoplus P_j\otimes L_j,\quad
 K_3=\ker(B\otimes W\to Q^\vee),\quad K_4=\ker(W^\vee\otimes W\to k).
$$
后两箭头分别由 $\beta(a(w,q))$ 和自然配对给出。

在各层尾和的过滤下，$\bar R=\operatorname{gr}R$ 的乘法恰为删去 $\delta$ 的公式，$\bar K=\bigoplus K_i$ 由 $K_1$ 生成。确实，取 $m_2$ 的一个矩阵指标得到 $QK_1=K_2$。$QK_2$ 恰为 $\rho_1^\vee$ 的像，由维数 $3H-e=\dim K_3$ 得 $QK_2=K_3$，同时得到 $K_3^\vee=\mathcal C$。$PK_2$ 张满所有 $\alpha_j\otimes L_j$，由一个输入的插值引理知其和为 $K_4$。

## 六　证明乘积映射满射

将 $J$ 按系数层分解。$J_1=0$，因为非对角元同时属于两个交为零的 $q_i(U)$，且 $K_1$ 中有零坐标的列必为零。$J_2=\bigoplus P_j\otimes L_j^{\otimes2}$。$J_4$ 的对偶为 $\mathcal E_2$，故由 $\alpha_j\otimes L_j^{\otimes2}$ 张成，维数 21。置 $\mathcal V=QJ_2$，它是 $\rho_2^\vee$ 的像，由第三节知该对偶映射为单射。又有 $PJ_2=J_4$。

在第三层，对称或交替矩阵只需检查一个收缩至 $Q^\vee\otimes W$ 的条件。此收缩满射，因为对偶核中的 $(x_i)$ 满足 $a(e_i,x_j)\pm a(e_j,x_i)=0$，其中 $i\ne j$。这给出 $\ker a$ 中缺一个坐标的向量，故只能为零。于是有精确表格

| 空间 | 对称部分 | 交替部分 |
|---|---:|---:|
| $J_2$ | 786240 | 262080 |
| $J_3$ | 8750322 | 3499335 |
| $\mathcal V$ | 8660736 | 2886912 |
| $J_3/\mathcal V$ | 89586 | 612423 |
| $\ker m_2$ | 89586 | 612423 |

最后两行相同源于 $D_0-f=b(3b-1)/2$。要把维数相等变成同构，需要真正使用三次项。两条列的乘积写作 $m_2+m_3$，其第三层的 $(i,j)$ 项为 $\delta(q_i(v),q_j(v'))$。行列收缩的对偶像之和就是 $\mathcal L$，因而
$$
 (J_3/\mathcal V)^\vee=(\ker\rho_2)/\mathcal L
 \hookrightarrow Y\otimes\mathcal E_2 .
$$
$t$ 给出 $U^{\otimes2}$ 与 $Y\otimes\mathcal E_2$ 的配对
$$
 (v\otimes v',y'\otimes[F])\longmapsto
 \sum_{i,j} t_{F(e_i,e_j)}(q_i(v),q_j(v'),y').
$$
这一定义消去两个迹项，同时交换两对输入时不变。反过来，任意这样的配对由唯一的允许的 $t$ 给出。只需在将一对基向量映到一个基向量的初等映射上读出各系数，再对称延拓。两个正负部分由此可以互相独立地任意选取。由 $\delta$ 定义，$m_3$ 与以上嵌入的对偶空间的配对恰是该配对的限制。因而 $m_3$ 在 $\ker m_2$ 上到 $J_3/\mathcal V$ 的两个分量都是通用方阵，必为同构。

现在将 $m_2+m_3$ 的像乘 $P$ 得整个 $J_4$，乘 $Q$ 模去 $J_4$ 得 $\mathcal V$。刚得到的同构补足第三层，再由 $m_2$ 满射补足第二层。因此 $\pi$ 满射且
$$
 \dim J=b^2+4D_0+21=13\,297\,998.
$$

## 七　证明乘积映射单射

令 $G=\bar K\otimes_{\bar R}\bar K$。用输入层数之和给 $K\otimes_R K$ 过滤，首项类产生满射 $G\twoheadrightarrow\operatorname{gr}(K\otimes_R K)$。只用这个方向。$G$ 由第二次的 $b^2$ 个张量生成，第四层的环元杀 $K_1$，故最高可能到第五次。

**第三次至多 $4D_0$ 维。** 一个线性泛函由其在 $q\cdot(u(v)\otimes u(v'))$ 上的值确定。把 $q$ 放在左、右因子上，得到恒等式
$$
 \sum_{j,h}\ell_{jh}(v')\mu_j(q_j,u_{jh}(v))=
 \sum_{j,h}\ell'_{jh}(v)\mu_j(q_j,u_{jh}(v')),
$$
其中 $\ell,\ell'$ 的每个分量从 $U$ 线性映到 $P_j^\vee$。

此等式实际对所有 $q\in T$ 成立。固定一对基向量 $v,v'$，把 $q$ 映到等式中所有 $\mu_j$ 值的线性映射秩至多
$N(d-\binom{s-2}3)=504252<y$，因为每块中在至多四个 $X_j$ 输入上收缩为零的三次型都在核中。这个映射只取决于 $u_j$。独立通用的 $Y\to T$ 对每对基向量都给出同一全像，故可扩展到任意 $q$，再由双线性推广到任意 $v,v'$。

于是可只看一块并省略 $j$。写 $\ell_h=(A_h,B_h)$，其中 $A_h$ 取值于对称双线性型，$B_h$ 取值于 $\operatorname{Sym}^2X$。取 $q$ 为纯三次型，得到
$$
 \sum_h x_h(v) B_h(v')=\sum_h x_h(v') B'_h(v)\quad\text{于 }\operatorname{Sym}^3 X.
$$
若 $x_1(v')=x_2(v')=0$，利用 $x_1(v),x_2(v)$ 可任意独立变化和多项式环无零因子，知 $B_h(v')=0$。对两边作此处理，知各映射都通过 $X^2$ 分解。逐个有序指标对得到
$\xi B_{hl}(\zeta)=\zeta B'_{lh}(\xi)$。固定非零 $\xi$ 并取与之独立的 $\zeta$，知 $\xi$ 整除 $B'_{lh}(\xi)$。约去后得 $B_{hl}(\zeta)=\zeta p_{hl}, B'_{lh}(\xi)=\xi p_{hl}$，其中 $p_{hl}\in X$ 固定。所以这部分至多 $4s$ 维。

在 $B,B'$ 全为零的核中，余下等式同理化成 $A_{hl}(\zeta)(x,\xi)=A'_{lh}(\xi)(x,\zeta)$，即同一个三线性型在两个不同的变量对上对称，故全对称。这部分至多 $4\dim Z$ 维，各块相加即得。

**第四次至多 21 维。** 一个泛函在 $p\cdot (u(v)\otimes u(v'))$ 上的值分别通过 $p u(v)$ 与 $p u(v')$ 分解。由 $K_3^\vee=\mathcal C$，必有 $L,L':U\to\mathcal C$，对所有 $j,v,v'$ 满足
$$
 \sum_h\mu_j(u_{jh}(v),L_{jh}(v'))=
 \sum_h\mu_j(u_{jh}(v'),L'_{jh}(v)).
$$
只需给满足该式的映射对作上界。

为此单独专门化一次。将 63 块分成七组，每组九块。组内的 $U\to X_j^2$ 取相同映射，七组联合满射到七份 $(k^s)^2$，因为 $14s=896<1323$。$Z_j$ 坐标与 $Y$ 仍可通用选取，$2b$ 个局部向量的独立性仍成立，故第三节关于 $\mathcal C$ 的全部结论仍成立。在该点选取 $\mathcal C$ 的一组列基，由维数不变这组列在通用情形仍为基。以上方程在此基下是参数为多项式的线性系统，通用核维数不超过特殊点的核维数。这里不要求第四节的二次满射在该特殊点成立。

在该特殊点，逐块比较 $\operatorname{Sym}^2X_j$ 分量，同第三次证明中的多项式整除，但公共因子现在是标量。故存在标量 $c_{jhl}$，使
$$
 (L_{jh}(v'))_X=\sum_l c_{jhl}x_{jl}(v'),\qquad
 (L'_{jl}(v))_X=\sum_h c_{jhl}x_{jh}(v).
$$
先在每块分别减去 $\sum_l c_{jhl}u_{jl}$ 及其转置对应项。这些局部项本身满足方程。剩余映射仅取值于 $Z_j$，并在两个局部 $X_j$ 输入都为零时为零。的确，此时方程一边为两纯三次型的乘积零，另一边可任意变动两个 $X_j$ 向量，迫使剩余三次型的每个收缩均为零。

取非零 $v_0$ 落在七组投影的共同核中。$L(v_0)$ 既在 $\mathcal C$ 中，又落入 $\bigoplus A_j\otimes L_j^\vee$。由第三节第二条，它来自 $Q_0\otimes\mathcal E_1$。在以 $v_0$ 为首向量的一组基中，利用每块 $2b$ 个向量的线性独立性，读取 $u_{jl}(v_0)$ 的系数就得到
$$
 c_{jhl}=\alpha_j F(l_{jh},l_{jl})
$$
其中 $F\in\mathcal D_2$ 对所有块相同。具体地，$(v_0\otimes\lambda)\otimes[A]$ 给出的系数为 $\lambda(l_{jl})\,\alpha_j(A l_{jh})$，求和正得所示公式。

所以减去的两套映射对每个输入都属于 $\mathcal C$。剩余映射也取值于 $\mathcal C$。对仅在一组有非零 $X$ 分量的输入，剩余映射的支撑至多九块，因而为零。此类输入张满 $U$，故只有上面的公共 $F$ 起作用。它仅通过 $\mathcal E_2$ 起作用，维数至多 21。

**第五次为零。** 映射
$\iota:U\otimes\mathcal E_1\to B^\vee,\quad v\otimes[A]\mapsto\sum_i a(Ae_i,q_i(v))$
单射，因为 $a$ 在 $Q_0$ 上的核恰对应于每个 $v$ 的标量映射。对 $\beta\cdot(u(v)\otimes u(v'))$，第五次泛函的左右分解通过 $K_4$，且 $K_4^\vee=\mathcal E_1$。由 $\beta$ 任意及 $\iota$ 单射，得到 $v\otimes F(v')=v'\otimes F'(v)$。取独立输入可见两映射皆为零。

综上，
$$
 \dim(K\otimes_R K)\le b^2+4D_0+21=\dim J.
$$
结合已证满射，$\pi$ 为同构，由第一节完成两阶消失的证明。

若正则模的内射维数有限，则它有一条各项有限生成的有限内射分解。事实上，对任一有限模的对偶取有限自由覆盖再对偶，即得到该模到有限个 $E$ 的直和的嵌入。由 $\operatorname{Hom}_R(-,E)\simeq\operatorname{Hom}_{\mathbb Q}(-,\mathbb Q)$，$E$ 内射。反复对余核作此构造，有限上界和维移保证到达内射模。有限内射模又是上述直和的直和项。对偶后 $E$ 遂有有限投射维数。在局部环上取其极小自由分解。若末个非零自由项次数为正，其微分矩阵各项属于 $\mathfrak m$，会杀掉某个基向量的非零 socle 倍数，与单射矛盾。故 $E$ 自由，按维数比较秩为一。但 $\operatorname{Soc}E=(R/\mathfrak m)^\vee$ 维数为一，$\operatorname{Soc}R$ 维数为三，矛盾。于是 $\operatorname{injdim}_R R=\infty$。

**第三阶及所有更高阶均非零。** 逐层提升得 $\mu_R(K)=b,\ \dim\mathfrak mK/\mathfrak m^2K=2f$。设 $K'_i=\Omega_R^iE,\ \beta_i=\mu_R(K'_i)$，$n=\dim R$。由极小性和正合性，$K'_{i+1}/\mathfrak m K'_{i+1}$ 满射到 $\mathfrak mR^{\beta_i}/\mathfrak m^2R^{\beta_i}\to\mathfrak m K'_i/\mathfrak m^2 K'_i$ 的核。故 $\beta_2\ge be-2f$，且一般地 $\beta_{i+1}\ge e\beta_i-n\beta_{i-1}$。由于 $eb>6n,\ e^2>4n$，由 $\beta_0=3,\ \beta_1=b$ 归纳得 $\beta_i>e\beta_{i-1}/2$ 对所有 $i\ge2$ 成立。

对每个 $i\ge2$，由维移，$\operatorname{Tor}_{i+1}(E,E)$ 是 $K'_i\otimes_R K\to K^{\beta_{i-1}}$ 的核。源空间取模极大理想后维数为 $b\beta_i>2n\beta_{i-1}$，故核非零。当 $i=2$ 时余核是已经算出的 $K\otimes_R K$，从而第三阶的维数至少为 $b(be-2f)-2nb+b^2+4D_0+21=1\,014\,439\,130\,292$。有理数专门化时，$K_i$ 各层在抽象坐标中不变，生成它们的三个首项乘法矩阵也满足第八节的次数与系数界，故该论证对专门化后仍成立。

## 八　确定的有理数取值

为给出无需通用参数的单个乘法表，固定
$B=\{\beta\in(W\otimes Q)^\vee:\sum_i\beta(e_i,q_i(v))=0\quad\forall v\in U\}$。
在 $Y$ 部分取矩阵单位，在 $Q_0$ 部分每个 $v$ 对应一个三阶迹零矩阵，基为六个非对角矩阵单位和 $E_{11}-E_{33},E_{22}-E_{33}$。$P_j$ 用二次单项式及其对偶基，$Z_j$ 按无序基三元组的取值作坐标。

对 $F^k_{ij}$，令 $r_j=\sum_iF^i_{ij}$，$s'_i=\sum_jF^j_{ij}$，
$\ell=(3r-s')/8,\ h=(3s'-r)/8$。定义
$\Pi F(x,x')=F(x,x')-x\ell(x')-x'h(x)$。它是到两个收缩都为零的子空间的投影，核为 $\mathcal T_2$，并与输入交换相容。取 $U^{\otimes2}\otimes Y\otimes\mathcal D_2$ 上具有独立系数的泛函 $\Xi$。第六节的配对用
$$
 \Xi(v,v',y',\Pi F)+\Xi(v',v,y',\Pi F^{\mathrm{op}})
$$
给出。这样得到全部允许的 $t$，并且系数公式的分母整除八。

令 $n=2596297,\ M=n^4$。按 $u_j,\eta_j,\Xi$ 的次序将所有参数从零开始依次编号，组内次序固定即可。[乘法表程序](experiments/quartic_table.js) 明确使用其中一个次序。第 $i$ 个参数取
$$
 p_i=\left(10^{80M}\right)^{(2M+1)^i}.
$$
这是一个完全确定的有理数域上例子。程序返回乘法系数的有限符号表达，每项只需记录分子系数及至多两个参数编号。

证明该代入保秩如下。将每个乘法系数乘八，所得整数多项式次数至多二，系数绝对值之和小于 $10^{40}$。实际上 $C=10^9>63^5$，$Q$ 基向量在 $T_j$ 的坐标范数不超过 $2C$，$\mu_j$ 坐标至多 $8sC^2$，与 $P$ 的基向量相乘至多再引入一个 $C$。$\Pi$ 作用于初等映射后所有系数绝对值和至多四，故三次修正的坐标至多八。

考虑三条首项乘法 $Q\otimes Q\to P,\ Q\otimes P\to B,\ P\otimes P\to W^\vee$，检验 socle 的矩阵，以及双边 bar 复形 $E\otimes R^{\otimes i}\otimes E$ 在 $i=1,2,3$ 的出微分。它们的所有子式阶数至多 $M$，每项是至多四个乘法系数的带符号和。各矩阵乘八后，任一 $r$ 阶子式总次数至多 $2M$，系数绝对值和至多 $r!\,10^{41r}<10^{80M}$，因为 $M<10^{26}$。先令 $p_i=z^{(2M+1)^i}$，不同单项式由进位制唯一性仍有不同指数。再取 $z=10^{80M}$，非零整系数多项式的最高项绝对值大于全部低次项绝对值之和。故所有这些秩均保持。结合律是多项式恒等式，也保持。双边 bar 复形来自自由 bar 分解，这里包含了进入第二阶的第三个微分。

由此得到有理数上的反例，扩域可用于每个特征零的域。固定有理数专门化并避开分母和保证秩的非零整数子式的素因子，还可在除有限多个素数外的全部素域得到例子。本文未确定这个有限例外集。

进一步，在奇特征中把标签改成 $(1,t_j,t_j^5)$，$t_j$ 为独立参数。三点行列式是非零多项式，用对称三线性型空间 $(\operatorname{Sym}^3 X_j)^\vee$ 即可照用上述证明，包括特征三。任意无限奇特征域都在相应非空开集中有有理点。对有限域 $k$，在代数闭包中取点，参数都在某个有限扩张 $l/k$ 中。把所得 $l$ 代数看成 $k$ 代数即可。任取非零 $k$ 线性泛函 $\lambda:l\to k$，合成给出 $R$ 同构 $\operatorname{Hom}_l(R,l)\simeq \operatorname{Hom}_k(R,k)$，因为非零 $l$ 线性泛函满射，且两端的 $k$ 维数相同。因此允许剩余域扩张时每个特征不为二的底域都有反例。

**显式表和系数上界的区别。** 不指定哪一组数字时，还能证明另有整数结构常数绝对值小于 $10^{70}$ 的有理数主例。若标签也改为 $(1,x_j,y_j)$，在每个奇数阶 $q>25n^2$ 的有限域上能要求剩余域就是底域。因为 $3^{30}>25n^2$，任意奇特征有限底域上取次数至多 30 的剩余域扩张即足够。

以上两个界均只针对这一尺寸的存在性结论。$10^{70}$ 不约束指定巨幂表的系数，扩张次数 30 也不对任意型数的推广作统一保证。

为证此点，使用抽象坐标。任一参数值下，二元乘积的第四层只用到 $pp'$ 和 $q\beta$ 两类正层乘积。后者用 $W\otimes Q$ 模去抽象 $u(U)$ 的固定商，故 socle 判别及第五节的 $K$ 分解都保持。只需让 $K_2$ 中的 $L_j$ 基向量随标签变化，读取最后两个坐标给出固定的坐标左逆。因此 $\dim K=2n$，逐行逐列的判据给出 $\dim J=j_0=13297998$。考虑两个线性映射
$$
 R\otimes K^{\otimes2}\longrightarrow K^{\otimes2}
              \longrightarrow F\otimes_R F
$$
其中第一个给出 $ax\otimes y-x\otimes ay$，第二个给出列乘积。它们的复合为零。通用点的秩分别为 $4n^2-j_0$ 和 $j_0$。允许标签变动时，乘法系数的总次数至多五。第一个映射中未参与乘法的因子在 $K$ 基下坐标固定，故两个映射的次数分别至多六、七。各取一个满秩子式，再乘三个首项乘法的满秩子式，得到次数至多
$$
 6(4n^2-j_0)+7j_0+5(f+H+3)<25n^2
$$
的非零多项式。非零点保证两个映射的秩均保持，给出两阶消失。逐个变量插值即证有限域断言。在有理数域上用原标签时，五个矩阵次数至多二，子式乘积次数小于 $9n^2$。在 $\{0,8,\ldots,72n^2\}$ 的直积上取非零点，分母自动消去，且 $10^{40}(72n^2)^2/8<10^{70}$。此界只证明存在性，查表程序使用上面给出的确定幂公式。

## 九　最小 Loewy 长度

这里允许任意底域和剩余域。若 $\mathfrak m^4=0$，两阶同时消失就强制 Gorenstein。因而上面的例子兼有最小可能的型数与最小可能的 Loewy 长度。

记 $l=R/\mathfrak m$，$S=\operatorname{Soc}R$，$r=\dim_l S>1$，以 $\ell$ 记长度。对偶保持长度，因为 $D(l)$ 是一维 $l$ 向量空间。沿用第一节，$F=R^r$，且 $\pi$ 是同构。因此 $J$ 包含于系数在 $\mathfrak m^2$ 的矩阵空间。

任一 $\lambda\in E\setminus\mathfrak m E$ 都能补成极小生成系。考虑只有一个对角元的矩阵得 $\operatorname{ann}\lambda\subseteq\mathfrak m^2$，由正交补知 $0:_E\mathfrak m^2\subseteq R\lambda$。设 $C=0:_R\mathfrak m^2$。对于 $a\in C$ 及模极大理想后独立的 $\lambda,\nu$，取 $x\lambda=a\nu,\ y\nu=a\lambda$。以 $x,y$ 为对角元、$-a$ 为两个非对角元的对称二阶块属于 $J$，故 $x,y,a\in\mathfrak m^2$。遍历生成系得 $CE\subseteq\mathfrak m^2\lambda$。由 $\mathfrak m^4=0$ 与对偶性，
$$
 C=\mathfrak m^2,\qquad
 \mathfrak m^2\lambda=\mathfrak m^2E=0:_E\mathfrak m^2 .
$$
设 $e=\dim_l\mathfrak m/\mathfrak m^2>0$。右边长 $1+e$，所以 $S=\mathfrak m^3$，否则选取在 $\mathfrak m^3$ 上为零、在 $S$ 上不为零的 $\lambda$，则 $\mathfrak m^2\lambda$ 落在单 socle 中，矛盾。对任意 $x\in\mathfrak m\setminus\mathfrak m^2$ 还有 $x\mathfrak m^2=S$。否则可取极小生成元 $\lambda$ 消去 $x\mathfrak m^2$，会使 $x\mathfrak m^2E=0$，与 $E$ 忠实且 $x\notin C$ 矛盾。

令 $f=\dim_l\mathfrak m^2/\mathfrak m^3$，$U=(K+\mathfrak m^2 F)/\mathfrak m^2 F$，$b=\dim_l U=re-f$。记 $p_j=\binom{j+1}2,\ a_j=\binom j2$。以覆盖逐行收缩系数在 $\mathfrak m^i$ 的对称矩阵到 $(\mathfrak m^iE)^r$，当 $i=2,3$ 时仅对角元即可满射。一次层上的相应映射单射，因为核元可由二次对角元修正到 $J$。所以 $p_r e\le rf$。$J$ 的对称部分模三次层的维数是 $p_r f-re$。其原像经同构 $\pi$ 必为翻转不动张量，而乘积模三次层仅依赖于 $U\otimes_l U$ 中的值。故 $p_b\ge p_r f-re$。

设 $G\subset J$ 为交替矩阵，特征二也要求零对角。把 $U$ 的基提升到 $K$，各对不同基向量的交替乘积经 $\pi^{-1}$ 再投影到 $U\otimes_l U$ 线性独立。因 $xG$ 在此映射下为零，得 $a_b\le\ell(G/xG)=\ell\ker(x:G\to G)$。而 $G$ 嵌入 $\mathfrak m^2$ 上的全部交替矩阵，$x\mathfrak m^2=S$，故该核长至多 $a_r f$。两式相减得 $b\ge rf-re$，代入 $b=re-f$ 可得
$$
 (r+1)e/2\le f\le 2re/(r+1),
$$
这要求 $(r+1)^2\le4r$，与 $r>1$ 矛盾。

在特征二可进一步把条件放宽为 $\mathfrak m^5=0$，见[特征二附稿](paper/characteristic_two.tex)。该结论不涉及更长的特征二局部环。

英文注 9.4 的翻转论证只排除特定参数构造。独立特征二附稿定理 1 处理所有满足该幂零条件的有限维交换局部代数，使用另外的矩阵估计，尚无相应 Lean 定理。

## 十　反例族和两个缩小版本

固定 $u_j,\eta_j$ 在满足秩条件的一点，改变三次项。$K\otimes_R K$ 除以极大理想后维数为 $b^2$，其根基的像总是 $\mathcal V\oplus J_4$。结合第七节上界，源空间维数对所有允许的 $t$ 不变。记第六节得到的两个方阵为 $A_\pm(t)$。由正合列，
$$
 \dim\operatorname{Ext}^1_R(E,R)=\dim\operatorname{Ext}^2_R(E,R)
 =\operatorname{corank}A_+(t)+\operatorname{corank}A_-(t).
$$
两个方阵可独立任意指定，所以从 $0$ 到 $702009$ 的每个共同维数都出现。特别是删掉三次项时两个维数恰为 $702009$，所以反例与其关联分次代数并不同构。

将反例与 $\mathbb Q[x]/(x^{h-4})$ 在有理数域上张量，可得任意 Loewy 长度 $h\ge5$ 的型数三反例。新环的 socle 为原环的 socle 乘 $x^{h-5}$。截断多项式环由读出最高次项的配对自对偶，将分解与它张量即知各阶 Ext 的消失情况保持。

允许每块的 $s_j$ 不同，还能缩小尺寸。下表后两行的证明见英文稿附录，所有参数的顺序与查表程序一致。

| 块数 | $b$ | Hilbert 函数 | 环维数 |
|---:|---:|---|---:|
| 63 | 1323 | $(1,583884,262080,1750329,3)$ | 2596297 |
| 24 | 807 | $(1,217352,98172,651249,3)$ | 966777 |
| 8 | 387 | $(1,50052,24972,149769,3)$ | 224797 |

24 块版取九块 $61$、四块 $62$、一块 $65$、十块 $66$。8 块版取六块 $60$、一块 $47$、一块 $27$。最小的一组需要更精细的低秩型计数、一次取值的余核计算以及六个小型非零子式。使用两个独立程序分别计算模素数的秩与所取子式的完整整数行列式，结果见 [模素数证书](certificates/eight_blocks.json) 和 [整数证书](certificates/eight_integers.json)。这些数值是已构造例子的大小，未声称环维数或嵌入维数最小。

## 十一　指定型数和两个 Ext 群的维数

**推广定理。** 在任意特征不为二的无限域上，可以要求剩余域等于底域。在前两阶 Ext 都消失的非 Gorenstein 交换 Artin 局部代数中，型数与 Loewy 长度的所有可能组合恰为
$$
                         (r,h),\qquad r\ge3,\quad h\ge5 .
$$
更强地，给定任意两个非负整数 $a_1,a_2$，存在型数三、Loewy 长度五的例子，满足
$$
             \operatorname{Ext}^i_R(E,R)\cong k^{a_i}\quad(i=1,2)
$$
作为 $R$ 模的同构。若取一般型数 $r\ge3$，只要 $r-2$ 整除 $a_1-a_2$，或 $a_1+a_2+1\ge r(r-1)(r-2)/2$，也能实现。这里给的是充分条件。对奇特征有限域，允许有限剩余域扩张后同样成立，右端的 $k$ 改为剩余域。

若剩余域为有限扩张 $l/k$，则 $a_i$ 表示上述半单模的长度，等于它在 $l$ 上的维数。按底域 $k$ 计算的维数为 $[l:k]a_i$。

**秩条件的推广。** 令 $W=k^r,\ l=r-1,\ p_i^\pm=i(i\pm1)/2$，标签在首坐标为一的仿射图上一般选取。第二节中的迹商现在满足 $\dim\mathcal E_i=r^{i+1}-ir^{i-1}$，$1\le i\le3$。在克拉默法则证明中把输入补至 $r$ 个即可。取值表达是 $r-1$ 个变量的总次数至多四的多项式，任意 $\binom{r+3}4$ 个一般点就能检测它是否为零。因为无限域上的全部点取值泛函张满多项式空间的对偶，可从中选一组基。

$\mathcal E_0,\mathcal E_1$ 分别在 $r,r+1$ 个一般点上单射。$\mathcal E_2$ 在 $r+2$ 个一般点上满射。固定目标 $j$，在其余标签中取不同的 $p,q$，用 $\alpha_p(x)\alpha_q(x')w$，其中 $\alpha_j(w)=1$，$w$ 消去另外 $r-1$ 点。固定 $p$ 变动 $q$，再变动 $p$，所得值张满 $(L_j^\vee)^{\otimes2}$。

令整数 $S$ 趋于无穷。取 $s_j=S+O(1)$，块数 $N$、$b$、$e$ 分别渐近于 $S,S^2,S^4$ 的正倍数。记
$$
\begin{gathered}
 d_j=s_j+\binom{s_j+2}3,\quad D_0=\sum d_j,\quad f=\sum s_j(s_j+1),\\
 L=D_0-f=\sum\binom{s_j}3,\qquad y=e-rb,\quad H=re-b .
\end{gathered}
$$
要求 $D_0/y\to r^2/(r-1)$。将块尽量平均地分成 $g=r^2+1$ 组。删掉任一组后，余下各块的 $d_j-lb$ 之和除以 $y$ 趋于
$$
 (1-1/g)\frac{r^2}{r-1}=r+1+\frac{1}{(r-1)(r^2+1)}.
$$
又 $r^2/(r-1)<r+2$，所以第三节循环分配的两种秩条件均成立。各块有 $lb$ 个独立向量，$\mathcal C$ 的维数为 $rH-e$，没有非零元仅支撑在一组上。

设第四节双线性型的秩为 $w$。其参数超越次数至多 $\min(p_l^+f,p_l^+(\max s_j)w)$，因为混合块秩至少 $2s_j$，纯块可由独立列恢复。由于 $f=O(S^3)$，该上界仍小于正交条件造成的损失。第七节第三次的局部收缩最多涉及 $2l$ 个向量，所以扩展到 $T$ 所需秩至多
$$
 \sum_j\left(d_j-\binom{s_j-2l+2}3\right)=O(S^3)<y .
$$
每块有 $l^2$ 个有序指标对，故 $\dim G_3\le l^2D_0$。第四次在同组共用向最大尺寸的 $l$ 份投影，再截去较小块不需要的坐标。联合投影的目标维数至多 $gl\max s_j=O(S)<b$，纯三次坐标足以保证 $lb$ 个向量独立，于是公共核与逐组支撑论证给出 $\dim G_4\le r^3-2r$。第五次仍为零。

**两个长方形矩阵。** $J_3$ 每个符号的行收缩仍满射，因为对偶核的非对角测试只涉及两个坐标，总会缺少一个坐标。令 $k_\pm,c_\pm$ 分别是 $\ker m_2$ 和 $J_3/\mathcal V$ 两个符号的维数，则
$$
 k_\pm=p_b^\pm-p_l^\pm f,\qquad c_\pm=p_r^\pm H-re-p_l^\pm D_0 .
$$
允许的三次修正仍给出两张任意独立的 $c_\pm$ 行、$k_\pm$ 列矩阵 $A_\pm$。这里只用迹商上的配对延拓和正负分解，无须在域中除以 $r$ 或 $r\pm1$。设 $M=K\otimes_R K$。由第七节上界及 $\pi(\mathfrak m M)=\mathfrak m J=\mathcal V\oplus J_4$，得
$$
 \dim M=b^2+l^2D_0+r^3-2r,\quad
 \pi|_{\mathfrak m M}:\mathfrak m M\xrightarrow{\sim}\mathfrak m J .
$$
故 $\pi$ 的核与余核均被极大理想杀掉，模去根基后分别对应 $A_+\oplus A_-$ 的核与余核。由第一节，第一阶 Ext 的维数是两个余核维数之和，第二阶是两个核维数之和。

**整数实现。** 取
$$
 \begin{aligned}
 b&=r(r-1)(r-2)S^2,\qquad e_0=b(b+1)/(r(r-2)),\\
 L_0&=\frac{rb^2-(r^2-2r-2)b}{(r-1)(r-2)}=A S^4-B_0 S^2 ,
 \end{aligned}
$$
其中 $A=r^3(r-1)(r-2),\ B_0=r(r^2-2r-2)$。给尺寸 $S,S+1,S+2$ 分别取 $(A-B_0)S,(4A+2B_0)S,(A-B_0)S$ 个块。因 $\binom S3$ 的二阶向前差分为 $S$，所得 $L$ 正好是 $L_0$。取 $e=e_0$ 时两张矩阵都为方阵，通用取值给出所有型数的反例，再用第十节的截断多项式环张量构造得到任意 $h\ge5$。

可作任意固定整数改变 $e=e_0+h_0,\ L=L_0+h_1$。每增加一个单位的 $L$，把一块 $S$ 与三块 $S+2$ 换成三块 $S+1$ 与一块 $S+3$。每减少一个单位则把三块 $S$ 与一块 $S+2$ 换成一块 $S-1$ 与三块 $S+1$。这是因为三阶向前差分为一。取充分大的 $S$ 后块数充足，所有渐近条件保持。

令 $\Delta=a_1-a_2$，对整数 $v$ 取
$$
 h_0=-r\Delta+(r-1)^2v,\quad h_1=-(r+1)^2\Delta+r(r^2-2)v .
$$
代入上式，令 $d_\pm=c_\pm-k_\pm$，得到
$$
 d_++d_-=\Delta,\qquad d_+=\frac{r(r-1)}2(\Delta-(r-2)v).
$$
当 $r-2$ 整除 $\Delta$ 时可令 $d_+=0$，尤其 $r=3$ 时只需 $h_0=\Delta,\ h_1=5\Delta$。否则 $d_+$ 取遍步长 $r(r-1)(r-2)/2$ 的等差数列，若区间 $[-a_2,a_1]$ 中的整数个数至少为该步长，就能取到其中一点。

把第一阶目标中的 $\max(d_+,0)$ 和第二阶目标中的 $\max(-d_+,0)$ 分配给正号矩阵，其余分配给负号矩阵。每张矩阵的目标余核与核之差均正确。因为 $k_\pm\sim b^2/2$，对充分大的 $S$ 总可指定所需秩。先在给定无限域上选取满足开条件的标签及 $u,\eta$，再线性求解相应的三次修正。有限域情形按第八节限制标量即可。证毕。

[精确参数程序](experiments/range.py) 可按给定的型数和两个目标维数输出一组满足这些秩不等式的尺寸。它生成尺寸及所需矩阵秩，主例的完整乘法表另见第八节。

**五个对照例子。** 固定 $N=63,b=1323$，给定 $z\in\{-2,-1,0,1,2\}$，置 $e=583884+z,\ u=5\max(z,0),\ v=5\max(-z,0)$。尺寸 $62,63,64,65,66$ 的块数依次为
$$
 (v,\ 32-u-3v,\ 3(u+v),\ 31-3u-v,\ u).
$$
此时 $f=262014,\ D_0=2886846+5z$。分十组后各组最多七块，原有秩估计仍成立。可得 $k_+=c_+=89784,\ k_-=612489,\ c_-=612489+z$。取最大秩并使用第八节的有理数专门化，环维数为 $2596231+4z$，两个 Ext 维数恰为 $(\max(z,0),\max(-z,0))$。在这五例中，$z=1$ 时仅第一阶非零且为简单模，$z=-1$ 时仅第二阶非零且为简单模（均指前两阶）。$z=0$ 时维数为 $2\,596\,231$，与主例的 $2\,596\,297$ 不同。英文论文第十节给出各项数值界。

## 附　用 bar 复形直接核对边界

这里仍用已证明的分次秩，但不需要原环的过滤张量乘积上界。给 $E_i=(R_{4-i})^\vee$ 赋权 $i$，其中 $R_j$ 表示第 $j$ 层，记 $\lambda_i=\lambda_{e_i}$。正规化的双边 bar 链为 $C_a=E\otimes\mathfrak m^{\otimes a}\otimes E$。两端也计入总权。微分写成 $\partial_0+\partial_1$，分别保持总权、增加一。增权项来自 $QQ\to B$ 的修正及其在 $E$ 上的转置。

先只看 $\partial_0$。分次代数上的 $G\to J$ 的像是 $J_2\oplus\mathcal V\oplus J_4$。第三、四次的维数上界等于各自像的维数，第五次为零。由第一节，分次二阶同调仅在权二，等于 $\ker m_2$。一阶仅在权三，等于 $J_3/\mathcal V$。

对 $T=\sum_{v,v'}T_{vv'}v\otimes v'\in\ker m_2$，以 $U$ 的基向量作为求和指标，令
$$
 z(T)=\sum_{v,v',i,j}T_{vv'}\lambda_i[q_i(v)|q_j(v')]\lambda_j .
$$
最左和最右两个边界部分因覆盖的关系而为零。中间一项在 $\partial_0$ 下为零。$z$ 单射，且 $C_3$ 的最低权是三，没有权二的边界，所以这些链表示全部分次二阶类。对 $M\in J_3$，令 $c(M)=\sum_{i,j}\lambda_i[M_{ij}]\lambda_j$。把左端提升到自由覆盖再取边界，得到各列张量相应的 $\lambda_j$ 的和，故其分次一阶类对应 $M\bmod\mathcal V$。原环上恰有
$$
 \partial z(T)=-c(m_3(T)).
$$
由第六节这给出两组分次同调间的同构。

固定同调次数 $a\in\{1,2\}$，取 $C_a$ 中任一非零循环 $x$，记其最低权分量为 $x_w$。由 $\partial x=0$ 有 $\partial_0x_w=0$。若 $x_w=\partial_0y_w$，取同权的 $y_w\in C_{a+1}$，用 $x-\partial y_w$ 代替 $x$，则结果为零或最低权严格增加。

当 $a=2$ 时，唯一可能的非零分次同调类在权二。因为 $C_3$ 无权二分量，此时 $x_2=z(T)$，其中 $0\ne T\in\ker m_2$。权三方程 $\partial_0x_3=-\partial_1z(T)=c(m_3(T))$ 与上述同构矛盾。当 $a=1$ 时，唯一可能的剩余类在权三。由同构选 $T$ 使 $[\partial_1z(T)]=[x_3]$，减去完整边界 $\partial z(T)$ 后再消去可能留下的 $\partial_0$ 边界。由于固定 $C_a$ 的权数有界，此过程有限终止。因此 $H_1=H_2=0$。消去二阶高权项用到了 $C_3$ 中的原像，此论证没有消去第三阶同调。

## 十二　已有结果和复核材料

- [Böhmler–Marczinzik](https://arxiv.org/abs/2608.09701) 的 48 维环是型数二。本项目两条有理数精确计算均得第一、二阶维数为 $0,36$，相应证书为 [张量交](certificates/BM_Q.json) 和 [极小分解](certificates/BM_resolution_Q.json)。
- [Avramov–Buchweitz–Şega](https://arxiv.org/abs/math/0208172) 研究对偶化复形与 Tachikawa 猜想。[Huneke–Şega–Vraciu](https://arxiv.org/abs/1409.1141) 的型数二障碍给出了这里的最小可能型数。
- 新构造的关键是四次块的对称乘法与三次修正同时使用。有理数例子的维数很大，本文的证明依赖有限维线性代数与超越次数估计。程序检查辅助秩与按需生成乘法表，未实际展开百万维环的整个 bar 复形。
- [数值及插值检查](experiments/check_quartic.js)、[乘法与对偶作用](experiments/quartic_table.js)、[小规模完整表测试](experiments/test_table.js) 和 [英文论文](paper/TwoVanishings/main.tex) 均可独立检查。严谨性以证明和精确证书为依据，尚未经过外部同行评议。

### 贡献与许可

Augenstern 发起并协调实验，负责项目维护与发布。GPT 通过 OpenAI Codex 主导数学探索、反例构造、证明推导、主例的 Lean 形式化和论文起草。独立的 Codex 会话承担数学复核、形式化审计、论文修订和发布准备。组织者尚未独立掌握或逐步核验全部论证。AI 审计不构成人类同行评议，独立人类专家审查仍待进行。本项目不代表 OpenAI，也未获其官方背书。联系渠道为 GitHub Issues。

Augenstern · Experiment Organizer & Project Maintainer · v0.1.0  
本项目有权许可的原创文字采用 [CC BY 4.0](LICENSE-CC-BY-4.0)。详见[贡献说明](AI_DISCLOSURE.md)与[第三方声明](THIRD_PARTY_NOTICES.md)。
