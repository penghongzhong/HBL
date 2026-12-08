# 动态选速版 §2.13 的移动相位核与主定理的速率投影

**修订稿完整环境仍为 11/13（84.62%）。** 本轮接续动态分支 `131e70022f17157c57b6384bafc7a7addac24e47`。尚待完成的两条是任意固定阶实际近似剖面 `thm:finite-profile-stage3` 和实际动态选速 II 型爆破 `thm:main`。11/2 的验收记录将完整四区消元、Kummer 终端代数支及区域能量估计纳入 §2.13。未取得登记散列为 `b1cb0889b46896d53468e3bb0be494b03f14a454e1edbbd1bd51ea23c0357e73` 的修订 TeX 原件，因而修订稿中慢项的具体组成仍待核对。[原验收范围](https://github.com/penghongzhong/HBL/blob/ef8c027de2485b9c4e166c97215743c4ef0c100d/verification/HBL_REVISED_212_STRICT_ACCEPTED_20261102.md) · [动态稿上轮记录](https://github.com/penghongzhong/HBL/blob/131e70022f17157c57b6384bafc7a7addac24e47/verification/HBL_DYNAMIC_213_PHASE_HESSIAN_20261208_CN.md)

## 原 Hartree 线性化中的一阶慢项

取 $W(r)=(1+r^2)^{-1/2}$、$P(f)=\kappa_H |x|^{-2}*f$、$\mathcal N(U)=P(|U|^4)|U|^2U$。本项目的归一化给 $P(W^4)=3W^2$。附录第一相位校正
$$
B_1(r)=W(r)\left(\frac{r^2}4-r\arctan r+\log(1+r^2)+\frac{\arctan r}{r}-1\right),\qquad r>0,
$$
在原点连续延拓为零，且在正半轴满足 $-\Delta_{\rm rad} B_1-3(1+r^2)^{-2}B_1=\Lambda W$。取项目平滑截断 $\chi$，其在 $t\le1$ 时为零、在 $t\ge2$ 时为一。记 $B_R(r)=(1-\chi(|r|/R))B_1(r)$，$U_{R,b}=W+i bB_R$。

这里 $D\mathcal N$ 是复场的实线性化。对任意实连续紧支 $B$、复连续紧支 $h=u+iv$ 和每一 $r>0$，$D\mathcal N(W+i bB)h$ 是关于实参数 $b$ 的至多六次多项式，其一次系数为
$$
K_B h=2WB\,P(W^4)(v+i u)+W^3 P(4W^2 Bv)+iW^2 B\,P(4W^3u).
$$
这三个项分别来自局部乘子、虚输入的非局部势、实输入的非局部势。公式允许 $h(r)\ne0$。对 $M>0$、$H\ge0$，当 $|B|\le MW$、$|h|\le HW$、$|b|M\le1$ 时，完整复值余项逐点满足
$$
\left|\big[D\mathcal N(W+i bB)-D\mathcal N(W)-bK_B\big]h(r)\right|
\le C b^2 M^2 H W(r)^5 .
$$

## 同时移动的截断与时间衰减

截断半径增大时，不能将上一式中的 $M$ 当作固定常数。真实四次背景密度的差为 $2b^2 W^2 B_R^2+b^4 B_R^4$。对支撑半径为 $L$、绝对值至多 $A$ 的可测径向密度，原核的缩放与泡势恒等式给 $|P(F)(r)|\le12 L A W(r/L)^2$，并给出原积分的绝对收敛。在 $R\ge1$、$R^2\le s$、$|b|\le1/s$ 下得到
$$
|P(|U_{R,b}|^4)(r)-3W(r)^2|\le \frac{9792}{s\sqrt{s}} W\left(\frac{r}{2R}\right)^2 .
$$
有限常数来自显式主控，未作优化。

- **固定观测球，整个抛物窗口。** 固定 $L\ge1$，$L\le R\le\sqrt{s}$，$s\ge2(1+4L^2)$。对任意连续紧支复测试 $h$，其正半轴支撑在 $[0,L]$ 且 $|h|\le H$，在全部 $0<r\le L$，减去 $bK_{B_1}h$ 的误差统一不超过 $C_L H s^{-3/2}$。这里可以用未截断的 $B_1$，因为测试所进入的各个非局部行限于该球，而远处改变的四次背景势被显式估计。
- **全部观测半径，较小的增长窗口。** 对 $s\ge100$、$1\le R$、$R^8\le s$、$|b|\le1/s$，所有满足 $|h|\le H W$ 的连续紧支复测试在每个 $r>0$ 均有
$$
\left|\big[D\mathcal N(U_{R,b})-D\mathcal N(W)-bK_{B_R}\big]h(r)\right|
\le C H W(r)^5 s^{-3/2}.
$$
  其中 $C$ 与 $R,s,r,H,h$ 无关。可取 $R=s^{1/8}$。两个估计的时间主控都满足 $\int_S^\infty s^{-3/2}\,ds=2/\sqrt S$。

## 径向能量中导数落在测试函数上的项

令 $G(z)=|z|^2z$。对每个复数 $k$，取从局部矩阵 $P(|U|^4)DG(U)$ 减去其在 $W$ 处零阶和一阶项所得的矩阵 $M$。逐点恒等式为
$$
Mk=[P(|U|^4)-P(W^4)]DG(U)k+b^2P(W^4)DG(iB_R)k.
$$
当 $R^2\le s$、$R\ge1$、$|b|\le1/s$ 时，$\|M(r)\|\le (9792\cdot363+36)/(s\sqrt s)$，从而在 $k=\partial_rh$ 时
$$
\|rM(r)\partial_r h\|_{L^2(dr)}\le \frac{9792\cdot363+36}{s\sqrt s}\|r\partial_rh\|_{L^2(dr)} .
$$
$r^2dr$ 是三维径向能量的测度，球面面积因子在两端相消。完整输出求导还会落在背景系数、径向势及依赖输入的非局部项上。这些是共同 Sobolev 算子界中的独立义务。

## 一阶慢项随截断运动的总变差

取随时间变化的 $R(s),b(s)$，$R\ge1$。实际源的导数满足
$$
\frac{|\partial_s(b B_R)(x)|}{W(x)}
\le K R^2\left(|b'|+|b|\frac{|R'|}{R}\right).
$$
若 $R(s)^2\le s^{1-\delta}$ 且括号内不超过 $D/s^2$，$\delta>0$，则一阶慢项在 $[S,\infty)$ 的加权变差上界为 $(30KD/\delta) S^{-\delta}$。此处的单位输入满足 $|h|\le W$、连续紧支，输出按 $W^5$ 归一。每一段均可重新选择单位输入和观测半径。这是加权点值拓扑内的估计。取 $R=s^{1/8}$ 时可用 $\delta=3/4$。

## 主定理的实际两通道投影

令 $J$ 为由项目两个归一化阈值测试得到的尺度列与相位列的行列式，$N$ 为用真实 Hartree 方程的外力列替换尺度列所得的行列式。对于满足原重整化方程、紧支测试可积且调制速度与两行正交的光滑轨道，$N=bJ$。在 $W$ 处严格有 $J(W)=-1$。四个归一化矩阵元各偏离泡处值至多 $1/4$ 时，$|J|\ge1/2$。紧支分部积分可将测试尺度导数移到原测试函数上。

对 $\mu=(2bq-1)/4$，在 $J\ne0$ 且相应导数存在时，
$$
\mu'=\frac{(qN)'-qbJ'}{2J}.
$$
若 $S>0$、$\delta>0$、$|J|\ge d>0$，同一轨道满足单一有符号缺陷界 $|(qN)'-qbJ'|\le2d C s^{-1-\delta}$，且 $\mu(S)-(C/\delta)S^{-\delta}>9/16$，则该轨道自身产生极限 $\mu_\infty>9/16$，并有 $|\mu(s)-\mu_\infty|\le(C/\delta)s^{-\delta}$。仍需构造解并由 PDE 推出缺陷界和阈值余量。

## 完整环境所需的余项

§2.13 要求在同一个高阶动态剖面上同时验证强残差、参数 Jacobian、共同算子估计 $\|B\|_{\mathcal B(\mathcal X_1)}+\|B\|_{\mathcal B(\mathcal X_{\rm f})}$（后者同时计入 $\dot H^1$ 和 $\dot H^{25/16}$ 正则性）、时间变化和数据的局部 Lipschitz 性。上列结论针对 $W+i bB_R$。11/1 早稿仅按辐射慢单项式定义慢 Hessian，在零辐射归一化喷射上遗漏了已验证的 $1/s$ 相位贡献。本轮提取的 $bK_{B_R}$ 可用于补这一项。该修补及加权点值估计不能单独验收整个 §2.13。指定速率 v7 独立存档于 `00123d64e1498f83f6e31d22bc7ef0f1633ee427`，维持 18/50。[v7 存档](https://github.com/penghongzhong/HBL/blob/00123d64e1498f83f6e31d22bc7ef0f1633ee427/HBL/V7/RESUME_20261206_CN.md)

## 严格复验

代码快照 [`ec162b2bd87a`](https://github.com/penghongzhong/HBL/tree/ec162b2bd87aea2e5ff4c9b250f52c8b21f9f026) 汇集本轮全部 14 个源码模块。每个文件均与对应成功提交逐字比对，逐根复核 42 条声明。固定编译器为 Lean 4.35.0-rc3，Mathlib 为 `a98628e16c11f5167f16124105ddce53efa9bfe5`。每次使用 `--trust=0 -DwarningAsError=true`，全部根的传递公理恰为 `propext`、`Classical.choice`、`Quot.sound`。

| 数学内容 | 源码 | 成功运行 | 核验根数 |
|---|---|---|---:|
| 原点归一化与正半轴受迫相位方程 | [PhaseFirstCorrectorODE](https://github.com/penghongzhong/HBL/blob/ec162b2bd87aea2e5ff4c9b250f52c8b21f9f026/HBL/TypeIIDynamicSelection/PhaseFirstCorrectorODE.lean) | [48003709916](https://github.com/penghongzhong/HBL/actions/runs/48003709916) | 5 |
| 复场实线性化的六次多项式和相位导数 | [FullPhaseHessian](https://github.com/penghongzhong/HBL/blob/ec162b2bd87aea2e5ff4c9b250f52c8b21f9f026/HBL/TypeIIDynamicSelection/FullPhaseHessian.lean) | [48003072969](https://github.com/penghongzhong/HBL/actions/runs/48003072969) | 3 |
| 所有正半径上的完整二阶加权余项 | [FullPhaseHessianUniform](https://github.com/penghongzhong/HBL/blob/ec162b2bd87aea2e5ff4c9b250f52c8b21f9f026/HBL/TypeIIDynamicSelection/FullPhaseHessianUniform.lean) | [48003710130](https://github.com/penghongzhong/HBL/actions/runs/48003710130) | 1 |
| 增长截断下的真实背景势及绝对收敛 | [MovingPhaseCorePotential](https://github.com/penghongzhong/HBL/blob/ec162b2bd87aea2e5ff4c9b250f52c8b21f9f026/HBL/TypeIIDynamicSelection/MovingPhaseCorePotential.lean) | [48003710124](https://github.com/penghongzhong/HBL/actions/runs/48003710124) | 6 |
| 两种截断在同一测试上的完整 Hessian 差 | [MovingCoreHessianLocalization](https://github.com/penghongzhong/HBL/blob/ec162b2bd87aea2e5ff4c9b250f52c8b21f9f026/HBL/TypeIIDynamicSelection/MovingCoreHessianLocalization.lean) | [48004076101](https://github.com/penghongzhong/HBL/actions/runs/48004076101) | 2 |
| 固定球、整个抛物窗口的完整一阶余项 | [MovingCoreLocalFirstVariation](https://github.com/penghongzhong/HBL/blob/ec162b2bd87aea2e5ff4c9b250f52c8b21f9f026/HBL/TypeIIDynamicSelection/MovingCoreLocalFirstVariation.lean) | [48004076209](https://github.com/penghongzhong/HBL/actions/runs/48004076209) | 2 |
| 全空间、增长内球的完整一阶余项 | [MovingPhaseHessianGain](https://github.com/penghongzhong/HBL/blob/ec162b2bd87aea2e5ff4c9b250f52c8b21f9f026/HBL/TypeIIDynamicSelection/MovingPhaseHessianGain.lean) | [48003709978](https://github.com/penghongzhong/HBL/actions/runs/48003709978) | 2 |
| 直接局部矩阵的径向能量乘子 | [MovingDirichletMultiplier](https://github.com/penghongzhong/HBL/blob/ec162b2bd87aea2e5ff4c9b250f52c8b21f9f026/HBL/TypeIIDynamicSelection/MovingDirichletMultiplier.lean) | [48004719963](https://github.com/penghongzhong/HBL/actions/runs/48004719963) | 3 |
| 每段可独立选择复测试与半径的变差 | [FullPhaseHessianVariation](https://github.com/penghongzhong/HBL/blob/ec162b2bd87aea2e5ff4c9b250f52c8b21f9f026/HBL/TypeIIDynamicSelection/FullPhaseHessianVariation.lean) | [48004440407](https://github.com/penghongzhong/HBL/actions/runs/48004440407) | 4 |
| 移动相位的真实时间导数与速度包络 | [MovingPhaseTimeSource](https://github.com/penghongzhong/HBL/blob/ec162b2bd87aea2e5ff4c9b250f52c8b21f9f026/HBL/TypeIIDynamicSelection/MovingPhaseTimeSource.lean) | [48004568868](https://github.com/penghongzhong/HBL/actions/runs/48004568868) | 2 |
| 在实际截断窗口内的加权算子总变差尾 | [MovingPhaseVariation](https://github.com/penghongzhong/HBL/blob/ec162b2bd87aea2e5ff4c9b250f52c8b21f9f026/HBL/TypeIIDynamicSelection/MovingPhaseVariation.lean) | [48004568903](https://github.com/penghongzhong/HBL/actions/runs/48004568903) | 2 |
| 真实 Hartree 两个紧支调制投影 | [SelectedModulationProjection](https://github.com/penghongzhong/HBL/blob/ec162b2bd87aea2e5ff4c9b250f52c8b21f9f026/HBL/TypeIIDynamicSelection/SelectedModulationProjection.lean) | [48003302019](https://github.com/penghongzhong/HBL/actions/runs/48003302019) | 4 |
| 标准泡行列式、四个矩的稳定性 | [ProjectedJacobian](https://github.com/penghongzhong/HBL/blob/ec162b2bd87aea2e5ff4c9b250f52c8b21f9f026/HBL/TypeIIDynamicSelection/ProjectedJacobian.lean) | [48003302003](https://github.com/penghongzhong/HBL/actions/runs/48003302003) | 4 |
| 由实际投影预算得到阈值极限与精确尾界 | [ProjectedClockLimit](https://github.com/penghongzhong/HBL/blob/ec162b2bd87aea2e5ff4c9b250f52c8b21f9f026/HBL/TypeIIDynamicSelection/ProjectedClockLimit.lean) | [48003709955](https://github.com/penghongzhong/HBL/actions/runs/48003709955) | 2 |
