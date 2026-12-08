# 动态选速 §2.13 的零辐射检验

修订稿的完整定理环境为 11/13。本文核对的是 11 月 1 日早稿中可以逐字查验的 Hessian 分拆和 11 月 2 日修订稿的公开验收条件。后者保留完整剖面的 Hessian 义务。已登记修订 TeX 的 SHA-256 是 `b1cb0889b46896d53468e3bb0be494b03f14a454e1edbbd1bd51ea23c0357e73`。本轮未取得该原件及慢项修改对照。已核对的早稿 SHA-256 为 `db27c28acb08bcaa939869a53b911e0c55e4ba3dc93a5723bd70192e7207a81c`。11 月 8 日的公开回顾保留了余项可积性，同时没有重列慢项清单。

本轮代码固定于 [f6a39816](https://github.com/penghongzhong/HBL/tree/f6a398163e61234f876d5bccb5ecb19c5b818412)。本轮列出的八份 Lean 源码已逐一对照其成功 CI 提交，内容一致。

## 允许的数据和需要满足的两个估计

取零终端辐射、零路径扰动和常参数 $(\mu,\vartheta)=(3/4,0)$。它属于早稿允许的参数图。同步归一化给 $q=3s$、$b=2/(3s)$、$\omega=0$、$\zeta_s=0$。该稿的慢线性部分按 $A_g,\overline{A_g},c_g$ 的正次单项式收集，因而在此数据上为零。即使计入零次的 $\mathbb V_{000}(\zeta)$，它沿常参数路径为常算子，其要求的衰减也迫使其为零。

设 $V$ 是候选剖面，$W(r)=(1+r^2)^{-1/2}$。在原文共同算子范数和强残差范数中，§2.13 要求的特别情形是
$$
D(s):=\|D\mathcal N(V(s))-D\mathcal N(W)\|_{\dot H^1_{\rm rad}\to\dot H^1_{\rm rad}}
\lesssim s^{-1-\epsilon},\qquad
\|iV_s+\Delta V+\mathcal N(V)+ib\Lambda V\|_{\dot H^1}\lesssim_{s_0}s^{-p},\quad p=M+1+\ell_{\rm lr}>1 .
$$
以上为复场的两个实分量上的估计。Hessian 中共同的拉普拉斯算子相消。

## 第一内区校正的直接检验

用 $P(F)=\kappa_H(|x|^{-2}*F)$ 表示含耦合常数的真实势，取项目已有的光滑紧支测试 $f=W\chi$，$\chi$ 支于 $[1/4,3/4]$ 且在 $1/2$ 的邻域为一。对任意复背景 $U$，在 $r=1$ 所有乘 $f(1)$ 的局部项都消失。此处
$$
T_U=D\mathcal N(U)f(1)= P(4|U|^2\Re(U)f)(1)\, |U(1)|^2 U(1),\qquad T_W>0.
$$
外面乘 $U(1)$ 的标量是实数，故 $|\Im U(1)|T_W\le |U(1)|\,|T_U-T_W|$。原稿归一化的第一相位校正在该半径为 $B_1(1)=W(1)(\log 2-3/4)<0$。于是若 $U(s,1)\to W(1)$ 且 $s\Im U(s,1)\to(2/3)B_1(1)$，该真实测试输出差不能是 $o(1/s)$。对恰取第一内核值 $U(s,1)=W(1)+i\frac{2}{3s}B_1(1)$ 的情形，严格核验给出了对所有 $s\ge1$ 的下界 $s|T_U-T_W|\ge [(2/3)|B_1(1)|T_W]/[W(1)+(2/3)|B_1(1)|]>0$。这一检验允许任意远区值，以及观察点上 $o(1/s)$ 的高阶校正。固定球面上的径向点值由临界能量范数控制，因此原算子范数的宣称会迫使该输出差为 $O(s^{-1-\epsilon})$。

## 不预设第一内区系数的纸面检验

以下推导针对早稿按原 Hamilton 能量的实 Hessian 线性化和上述辐射慢项定义。使用有限剖面在固定正环带上的连续代表、真实卷积收敛及弱时间测试合法性。前一节的 Lean 声明只承担其中明确列入严格记录的部分。

令 $A=|V|^2\Re V$、$B=|V|^2\Im V$、$A_0=W^3$。对支于另一正环带的非零实非负光滑测试 $f$，在输出环带上，真实导数的两分量恰为 $4A P(A f)$ 和 $4B P(A f)$。径向点值界 $|u(r)|\le(4\pi r)^{-1/2}\|\nabla u\|_2$ 将算子估计转为
$$
A P(A f)= A_0 P(A_0 f)+O_f(D(s)),\qquad B P(A f)=O_f(D(s)).
$$
右侧参照乘积在输出的紧环带上有正下界。因此 $A$ 在该环带不为零，且 $B/A=O(D(s))$。选择支于更远环带的测试，便能在任何给定的连通紧正区间同时固定 $A$ 的符号。时间连续性固定大时间的符号。

取三个彼此分离的紧正环带，分别用非负非零 $f_j$ 测试，并记 $m_j=\int |A| f_j$。在不同环带的乘积上，核有正的上下界。上式依次给 $|A(x)|m_j\asymp1$ 及 $m_i m_j\asymp1$（$i\ne j$），三个乘积使每个 $m_i$ 都有上下界。故在每个给定环带上 $|A|$ 有界且远离零，$\Im V=O(D(s))$。对于分离支撑的同一 $f$，$P(Af)$ 在输出环带上的一阶导数由 $m_j$ 一致控制，且其模有正下界。于是 $A$ 与 $A_0P(A_0 f)/P(Af)$ 相差趋于零，给出沿任意 $s_n\to\infty$ 的局部一致子列紧性。对极限再以任意分离测试检验，正半径上角平均核在不同半径处严格为正，得到 $A_\infty(r)A_\infty(\rho)=W^3(r)W^3(\rho)$。由连续性和固定符号 $\sigma$ 得 $\Re V\to\sigma W$ 紧局部一致。

再取一个非负光滑实测试 $f_0$，在输出环带上等于一。实对角输出在那里等于
$$
4A P(A f_0)+P(|V|^4)(|V|^2+2(\Re V)^2).
$$
对所有充分大的 $s$，两项均非负，算子差估计给定输出的一致上界，故 $P(|V|^4)|V|^2$ 有界，$\Im\mathcal N(V)=O(D(s))$。

最后取 $0\le\varphi\in C_c^\infty(1/4,1/2)$ 非零。令 $a(s)=\langle\Re V,\varphi\rangle$，则 $a$ 有有限极限。由 $\Lambda W=(1-r^2)/[2(1+r^2)^{3/2}]$ 在该环带为正，有 $\langle\Lambda\Re V,\varphi\rangle\to\sigma\langle\Lambda W,\varphi\rangle\ne0$，其中可将径向导数分部积分至测试函数。对原残差取虚部并分部积分，有
$$
a'(s)=-\frac{2}{3s}(\sigma\langle\Lambda W,\varphi\rangle+o(1))+O(D(s))+O(s^{-p}).
$$
若 $D(s)=O(s^{-1-\epsilon})$，则 $s a'(s)$ 有非零极限。这与 $a(s)$ 有有限极限矛盾。更一般地，只要 $D(s)\to0$ 且该固定残差测试可积，对上式积分即得 $\int_S^R D(s)\,ds\ge c\log(R/S)-C$，其中 $S$ 充分大且固定。

该矛盾针对早稿 §2.13 的两项同时要求。要修补这一构造，需要在同一背景的真实线性化中提取尺度调制的一阶作用，或构造消去它的协变变换，并证明所剩的整个算子及非线性残差满足原要求。动态选速爆破解是否存在仍是独立问题。

## 已验算的修补分量

设 $U_b=W+i bB$，$B$ 实值连续，$f$ 实值连续紧支。在 $r>0$、$f(r)=0$ 处写 $P_0=P(4W^3f)$、$P_2=P(4WB^2 f)$。原线性化给出精确恒等式
$$
\Im D\mathcal N(U_b)f-bW^2 B P_0=b^3(B^3P_0+W^2 BP_2)+b^5 B^3 P_2.
$$
在每个固定紧输出集与 $|b|\le1$ 上，提取一次项后这个观测的余项为 $O(|b|^3)$。当 $B$ 连续紧支时，完整背景势的径向积分也绝对收敛。未截断的 $B_1$ 在无穷远线性增长，正式物理剖面需使用实际截断、匹配，并计入随时间移动的误差。完整 §2.13 还需要其他通道、共同空间的全算子界及其余四区残差条件。

## 四区场的外拼接球面

同一 Fredholm–Kummer 谱修补 $Q$ 的外界面位于 $2aB$。在通常的 $L<aB$ 下，$Q$ 在 $r>5aB/3$ 已恒零；沿连续的移动截面，其自身完整残差在该球面每点的开邻域恒零。将它叠加在同一背景 $U$ 上后，真实残差差在该处为 $[P(|U+Q|^4)-P(|U|^4)]|U|^2 U$。对原势行绝对可积、四次密度差可测且其 $\rho^2 d\rho$ 质量有限、外界面背景连续的情形，此反馈在球面两侧连续。该观察单独没有给出内侧界面的曲率匹配与全域正时间增阶。

## 可重放的严格证据

环境固定为 Lean 4.35.0-rc3 和 Mathlib `a98628e16c11f5167f16124105ddce53efa9bfe5`。目标源码以 `--trust=0 -DwarningAsError=true` 核验，逐根检查的传递公理均为 `propext`、`Classical.choice`、`Quot.sound`。以下记录中，定理的精确前提保留在源码里。

| 对象 | 成功的严格运行 |
| --- | --- |
| 真实 Hessian 的测试下界、手稿第一相位校正的精确观测值 | [47998099908](https://github.com/penghongzhong/HBL/actions/runs/47998099908) |
| 同一物理测试的径向临界能量点值界 | [47997655539](https://github.com/penghongzhong/HBL/actions/runs/47997655539) |
| 归一化相位喷射与快衰减临界算子范数的不相容 | [47997850117](https://github.com/penghongzhong/HBL/actions/runs/47997850117) |
| 一次慢项的准确提取、紧输出集三次余项、截断背景势收敛 | [47998300728](https://github.com/penghongzhong/HBL/actions/runs/47998300728) |
| 固定弱测试的对数漂移矛盾 | [47996775822](https://github.com/penghongzhong/HBL/actions/runs/47996775822) |
| 原 Hartree 残差的虚部弱平衡及对数漂移判据 | [47996884957](https://github.com/penghongzhong/HBL/actions/runs/47996884957) |
| 谱四区真实校正在最外拼接球面的完整残差 | [47996554260](https://github.com/penghongzhong/HBL/actions/runs/47996554260) |
| 最外界面处非局部反馈的连续性 | [47996776006](https://github.com/penghongzhong/HBL/actions/runs/47996776006) |

[11 月 2 日修订范围](https://github.com/penghongzhong/HBL/blob/ef8c027de2485b9c4e166c97215743c4ef0c100d/verification/HBL_REVISED_212_STRICT_ACCEPTED_20261102.md) · [11 月 8 日保留环境复述](https://github.com/penghongzhong/HBL/blob/ef8c027de2485b9c4e166c97215743c4ef0c100d/verification/HBL_213_GREEN_MOVING_TWO_CHANNEL_20261108.tex#L4416-L4432)
