# 同一二次集中近似解的二阶核心校正

## 全空间结论与证明入口

动态原稿严格验收为 **11/13（84.62%）**。本稿固定单一集中长度 $\ell(t)=(T-t)^2$。设 $s=[3(T-t)^3]^{-1}$，$F$ 为泡变量残差，$E$ 为物理残差。加入二阶实核并对齐两次截断间的常数后，同一全空间候选满足
$$
 \|F(s)\|_{\dot H^1}\asymp_\delta s^{-5/3},\qquad
 \|E(t)\|_{\dot H^1}\asymp_\delta T-t .
$$
残差的上下界、非零终端辐射、有限质量和两条终端展开都在本文证明。下文先证只用二阶实核时的中间指数 $17/12$，再证明最终指数 $5/3$。未加外力的时变非线性演化还需控制横向误差和选取双曲方向。文中另证，在允许相位与尺度变化的轨道族附近，若一条精确轨道到该族的能量距离为 $O(s^{-5/12})$ 并留在参数区间内部，则其两个参数都有极限。这个距离已在冻结的后向方程中达到，完整时变方程中的实现仍是存在性缺口。

- [瞬时径向 Hessian 的三个负特征值与带质量的强制性](HBL_QUADRATIC_MOVING_MORSE_INDEX_20261208_CN.md)。含对同一最终轨道的证明。
- [真实运动线性化与原非线性方程的尺度、相位调制](HBL_QUADRATIC_MOVING_MODULATION_20261208_CN.md)。以未作外区守恒校准的最终轨道定义两参数族。
- [在同一条改进轨道上精确校准质量、能量与三个残差配对](HBL_QUADRATIC_CONSERVATION_20261208_CN.md)。包括保留残差双侧阶的验证，以及有限质量精确解必须满足的终端展开。
- [完整时变线性化的相位调制恒等式 Lean 源码](https://github.com/penghongzhong/HBL/blob/46698777e6519b7569f0570ff333fbc8fd0e4173/HBL/TypeIIDynamicSelection/MovingPhaseColumn.lean) 与[严格 CI 及两条声明的传递公理](https://github.com/penghongzhong/HBL/actions/runs/48017733479/job/147310832942)。对真实 $DN(U)$，$\mathscr L_U(i a U)=ia\mathcal F_b(U)-a' U$；容许同时存在尺度和相位漂移。其余本轮整体分析估计的验收级别为纸面证明。

## 二阶实核的中间估计

对 $P(f)=(3/\pi^2)|\cdot|^{-2}*f$、$N(u)=P(|u|^4)|u|^2u$，沿用 [上轮全空间构造](https://github.com/penghongzhong/HBL/blob/df385f3938411dd5b6f41df068ebc670339240b4/verification/HBL_ONE_ORBIT_QUADRATIC_RATE_APPROXIMATION_20261208_CN.md) 的记号，$\tau=T-t,\ \ell=\tau^2,\ s=1/(3\tau^3),\ b=2/(3s),\ R=\sqrt s$。存在有限质量径向场 $v$，其全空间真实残差满足
$$
 \|i U_s+\Delta U+N(U)+ib\Lambda U\|_{\dot H^1_y}
 \lesssim s^{-17/12},\qquad U(s,y)=\sqrt\ell\,v(t,\ell y).
$$
即物理原方程残差满足 $\|i v_t+\Delta v+N(v)\|_{\dot H^1_x}=O(\tau^{1/4})$，其终端时间积分为 $O(\tau^{5/4})$。定理保留上轮的非零终端辐射 $ih$、$\|v-W_\ell-ih-\tau H\|_{\dot H^1}=O(s^{-5/12})$、$\|v-ih-\tau D\|_{L^2}=O(\tau^{7/4})$。下述估计为纸面证明。

这里 $W=(1+r^2)^{-1/2}$，$D=\Delta h+P(h^4)h^3$，$H=D-1/|x|$，$h=\chi(|x|/\delta)(|x|/2+d|x|^2)$，$6d=-(\pi/8)P(h^4)(0)$。$r=|y|$ 用于泡坐标，$\rho=|x|$ 用于物理坐标。$\chi_R=\chi(r/R)$、$d_R=1-\chi(r/(4R))$，$\chi$ 是原来的光滑截断。$B_1$ 是 $(\Delta+3W^4)B_1=-\Lambda W$ 的显式正则首相位，$J=B_1-r/4$。保留 $Y=\sqrt\ell h(\ell y)+b\chi_RJ$ 与 $q=\ell d_R H(\ell y)$。另外 $X$ 是 $L_+X=W^3$ 的已定首校正，$X_\infty=-\pi/8$，$L_+=-\Delta-9W^4-4W^3P(W^3\cdot)$。

## 第二阶真实椭圆逆

记
$$
 S_2=6W^3P(W^2X^2)+12W^2X P(W^3X)+9W^3X^2+3W^2X.
$$
上述四项由 $P((W+zX)^4)(W+zX)^3+z(W+zX)^3$ 的 $z^2$ 项展开得出。它们满足 $|S_2|\lesssim\langle r\rangle^{-2}$、$|S_2'|\lesssim\langle r\rangle^{-3}$。例如将势在 $|y-y'|<r/2$ 附近的导数移至密度，并在其外使用核或其导数；$W^2 X^2$ 及其导数分别受 $C\langle r\rangle^{-2}, C\langle r\rangle^{-3}$ 控制，$W^3X$ 多一幂，故对应势分别是 $O(\langle r\rangle^{-1})$ 和 $O(\langle r\rangle^{-2}\log(2+r))$，一阶导数再多一幂。

存在径向 $T$ 满足 $L_+T=S_2$、$|T|\lesssim\log(2+r)$，以及远端 $|\partial_r^j T|\lesssim r^{-j}$，$j=1,2$。先置
$$
T_0(r)=-\int_0^r t^{-2}\int_0^t x^2S_2(x)\,dx\,dt.
$$
于是 $-\Delta T_0=S_2$，$T_0=O(\log(2+r))$。欲求 $T=T_0+k+g$，$g\in\dot H^1_{\rm rad}$，其源 $S_2-L_+(T_0+k)$ 属于 $L^{6/5}$。事实上 $W^4(T_0+k)=O(\langle r\rangle^{-4}\log(2+r))$，而 $P(W^3(T_0+k))$ 有界，故可乘上 $W^3\in L^{6/5}$。取 $Z=\Lambda W$。将非局部项互换后，$L_+ Z=0$ 给出
$$
\int (L_+1)Z=\int\Delta Z=4\pi\lim_{r\to\infty}r^2Z'(r)=2\pi.
$$
对称核的相关双线性积分由 HLS 绝对收敛。有唯一 $k$ 使此新源与 $Z$ 配对为零。$L_+$ 是 $-\Delta:\dot H^1_{\rm rad}\to\dot H^{-1}_{\rm rad}$ 的紧扰动：局部乘法靠 $W^4\in L^{3/2}$ 与局部紧嵌入；对非局部项，乘以 $W^3$ 从 $\dot H^1$ 到 $L^{3/2}$ 紧（先紧支逼近 $W^3\in L^2$），再用 HLS 的 $L^{3/2}\to L^3$ 界。真实径向核是 $\mathbb R Z$，见 [Li–Liu–Tang–Xu，附录 A](https://arxiv.org/html/2310.14646v2#A1)。Fredholm 择一律即给出 $g$，可加 $Z$ 固定规范。$g$ 在远端由径向能量引理为 $O(r^{-1/2})$；在有界球，$W^3g\in L^6_{\rm loc}$ 且 $W^3 g\in L^{3/2}$，分近远区得到 $P(W^3g)$ 局部有界，椭圆正则性给出局部有界的 $g$。再由径向方程 $|(r^2T')'|\lesssim r^2\langle r\rangle^{-2}$ 积分，消去原点奇解，得到所述导数界，原点二阶导数亦有界。

## 随时间的中心矩与校正后的实核

取显式的参考场 $W+q+iY$，定义
$$
 p_{\rm ref}=P(|W+q+iY|^4-W^4),\quad m=p_{\rm ref}(0),\qquad
 A=W+m\chi_RX+m^2\chi_RT,\quad U=A+q+iY .
$$
对实际场记 $p=P(|A+q+iY|^4-A^4)$，$P_A=P(A^4)$，另记 $z_0=\sqrt\ell h(\ell y)$、$P_0=P(h^4)$。有
$$
 |m-\ell P_0(0)|\lesssim\ell^2,\quad |s m'|\lesssim\ell,\quad |p-\ell P_0(\ell y)|\lesssim\ell^2,
$$
$$
 |\nabla_y[p-\ell P_0(\ell y)]|\lesssim G,\qquad
 G=\ell^3\log(2/\ell)+\ell R^{-3}+b^4R^3+\ell b^2R .
$$
这些势、截断及求导的界如下。

1. $P(z_0^4)=\ell P_0(\ell y)$。$Y^4-z_0^4$ 和它的一阶导数支于 $2R$ 内，分别受 $Cb^4\langle r\rangle^3,Cb^4\langle r\rangle^2$ 控制，所以势和势梯度分别为 $O(b^4 R^4),O(b^4 R^3)$。$2W^2Y^2$ 及导数支于 $r\le D_1/\ell$（$D_1>2\delta$ 固定），界为 $Cb^2,Cb^2/\langle r\rangle$。对核积分，势 $O(b^2/\ell)$，势梯度 $O(b^2\log(2/\ell))$。后式用径向递减的上界 $\langle r\rangle^{-1}\mathbf1_{r\le D_1/\ell}$ 与径向递减核卷积的最大值在零点。
2. 加入 $q$ 后在 $4R\le r\le D_1/\ell$ 有 $|q|\lesssim\ell$、$|q'|\lesssim\ell/r$、$|q|\lesssim W$、$|Y|\lesssim br$。增加的四次密度受 $C(\ell^3+\ell r^{-3})$、其一阶导数受 $C(\ell^3/r+\ell r^{-4})$ 控制。在 $r>D_1/\ell$ 它们为 $O(r^{-4}),O(r^{-5})$。对内侧截断的幂尾 $r^{-3},r^{-4}$ 在半径 $R$ 缩放，其势分别是 $O(R^{-2}),O(R^{-3})$，其余各项可照第 1 点积分。因此参考势满足以上零阶、一阶界（去掉 $\ell b^2 R$ 项）。
3. 利用 $P(f)(0)=4\pi\kappa_H\int f(r)\,dr$，直接求 $m'$。$s\partial_sY$ 与 $Y$ 均受 $Cb\langle r\rangle\mathbf1_{r\le D_1/\ell}$ 控制。$s\partial_s q$ 与 $q$ 在 $4R\le r\le D_1/\ell$ 均受 $C\ell$ 控制，区外 $q=-1/r$ 不随时间变。将这些界逐项用于四次密度的中心积分：$\int_0^{D_1/\ell}b^4\langle r\rangle^4dr=O(\ell)$，$W^2Y(s\partial_s Y)$ 的积分为 $O(b^2/\ell)$，含 $q$ 的项如上是 $O(\ell^2)$。故 $|s m'|\lesssim\ell$。
4. $q$ 与 $A-W$ 支集分离，因此 $p-p_{\rm ref}=2P((A^2-W^2)Y^2)$。由于 $|m|\lesssim\ell$，$m R\ll1$，$|A|\lesssim\langle r\rangle^{-1}$，$|\nabla A|\lesssim\langle r\rangle^{-2}$，$|A^2-W^2|\lesssim\ell\langle r\rangle^{-1}$ 与相应一阶导数界成立。该新增密度和梯度分别由 $C\ell b^2\langle r\rangle,C\ell b^2$ 控制在 $r\le2R$，势与梯度因而至多 $C\ell b^2 R^2,C\ell b^2 R$，分别为 $O(s^{-5/3})$ 和 $O(s^{-13/6})$。这完成了总势的核对。

在球 $r\le8R$，由径向性 $\nabla P_0(0)=0$ 且 $P_0$ 二阶导数有界可知
$$
 |p-m|\lesssim\ell^3r^2+Gr+\ell b^2R^2,\qquad |\nabla p|\lesssim\ell^3 r+G .
$$
这里 $|p(0)-m|\lesssim\ell b^2 R^2$。因为 $\|r^2\nabla A^3\|_2+\|r A^3\|_2+\|A^3\|_{H^1}\lesssim1$，球内 $\|\nabla[(p-m)A^3]\|_2=O(s^{-5/3})$。

## 静态实核的全空间估计

有
$$
\|\Delta A+N(A)+mA^3\|_{\dot H^1}\lesssim s^{-17/12}.
$$
第一阶截断的代价 $O(|m|R^{-3/2})$ 由上轮静态实核的证明。对二次项，把 $S_2$ 中的各个 $X$ 换成 $\chi_R X$ 得 $S_{2,R}$。$\|S_{2,R}-S_2\|_{\dot H^1}\lesssim R^{-1}$；含内卷积的差中，来自 $W^2X^2$ 和 $W^3X$ 的截尾势与势梯度界分别为 $O(R^{-1}),O(R^{-2})$ 和 $O(R^{-2}),O(R^{-3})$。外侧的 $W^2(1-\chi_R)X$ 自身梯度是 $O_{L^2}(R^{-3/2})$；涉及 $P(W^3X)$ 的外侧项另有 $O(r^{-2}\log(2+r))$ 势衰减。对 $L_+(\chi_R T)-S_2$，拉普拉斯交换子的梯度为 $O_{L^2}(R^{-3/2}\log(2R))$。外部 $(1-\chi_R)S_2$ 梯度为 $O_{L^2}(R^{-3/2})$；实非局部交换子的内侧势由截尾 $W^3T$ 的 $O(R^{-2}\log(2R))$ 势及相应一阶界处理，外侧乘子 $W^3$ 与一阶导数在外尾的 $L^2$ 范数均不超过 $C R^{-3/2}$。所以二次系数剩余的梯度范数不超过 $C R^{-1}$。

以下给出 Taylor 余项的一致性。对介于 $0,m$ 的 $z$，令 $a=W+z\chi_RX+z^2\chi_RT$，$M=\log(2R)$。对于 $k=3,4$，$j=0,1,2,3$，
$$ |\partial_z^j a^k|+\langle r\rangle|\nabla\partial_z^j a^k|
 \lesssim M^j\langle r\rangle^{-k+j} .$$
对 $j>0$ 还支于 $r\le2R$。对 $\partial_z^3[P(a^4)a^3]$ 依次将 $j$ 个导数放到势。$j=0$ 用 $|P(a^4)|+\langle r\rangle|\nabla P(a^4)|\lesssim\langle r\rangle^{-2}$。$j=1,2,3$ 时，各势及其一阶导数均为 $O(M^4)$：最慢源 $\mathbf1_{r\le2R}\langle r\rangle^{-1}$ 的势至多 $CM$。另一个三次因子及其梯度的 $L^2$ 范数至多 $CM^3\sqrt R$（最慢衰减在 $j=1$）。同样 $\partial_z^3(za^3)$ 的梯度范数满足此界。故 Taylor 三次余项 $O(|m|^3\sqrt R M^7)=o(s^{-17/12})$。二阶系数中含 $\chi_R T$ 的项与 $\Delta A$ 恰组成 $-m^2 L_+(\chi_RT)$。于是静态总误差由 $O(|m|R^{-3/2}+m^2R^{-1}+|m|^3\sqrt R M^7)$ 控制。

## 泡核与过渡层的真实残差

在 $r\le8R$ 估计梯度积分，无需对区域指示函数求导。写 $T_b=\partial_s+b\Lambda$。$T_b z_0=0$；对 $X_R=\chi_R X$，
$\|\nabla X_R\|_2+\|\nabla\Lambda X_R\|_2\lesssim\sqrt R$，$\chi_RT$ 增加对数 $M$。以同样方式处理 $s\partial_s\chi_R$。故
$$
 \|T_b A-b\Lambda W\|_{\dot H^1}\lesssim s^{-1}\ell\sqrt R,qquad
 \|T_bY\|_{\dot H^1}\lesssim s^{-2}\sqrt R.
$$
球内 $\|\nabla T_b q\|_2\lesssim b\ell\sqrt R$，因为此处 $H(\ell y)=6d+O((\ell r)^3)$ 且 $q$ 只在 $4R\le r\le8R$ 出现。同理 $\|\nabla\Delta q\|_{L^2(r\le8R)}\lesssim\ell R^{-3/2}$。对 $r\le8R$，$z_0=br/4+d\ell^{5/2}r^2$。因此 $\Delta Y+3W^4Y+b\Lambda W$ 的梯度范数是 $O(\ell^{5/2}+bR^{-3/2})$：曲率常数 $6d\ell^{5/2}$ 的梯度为零，$\nabla(W^4r^2)\in L^2$。其余项为
$$
 b(1-\chi_R)\bigl[(2r)^{-1}+3W^4r/4+\Lambda W\bigr]+
 b(2\nabla\chi_R\cdot\nabla J+J\Delta\chi_R);
$$
括号在远端为 $O(r^{-3})$ 且一阶导数为 $O(r^{-4})$，$J$ 在截断带有界且前两阶导数依次损失 $r,r^2$。

令 $P_W=P(W^4)=3W^2$。除了已经处理的 $\Delta A+N(A)+mA^3$、$(p-m)A^3$ 与线性虚项 $3iW^4Y$，当三次因子先取 $C(A+iY)$（$C(v)=|v|^2v$）时，还剩实项 $(P_A+p)A Y^2$ 及虚项
$$
(P_A-P_W)W^2Y+P_A(A^2-W^2)Y+pA^2Y+(P_A+p)Y^3 .
$$
有 $\|P_A-P_W\|_{W^{1,\infty}}\lesssim\ell$，故第一虚项在球内的梯度至多 $C\ell b\sqrt R$（$|Y|\lesssim b\langle r\rangle$, $|Y'|\lesssim b$）。下一项由 $P_A$ 的衰减为 $O(\ell b)$；$pA^2Y$ 的梯度为 $O(\ell b+\ell^2 b\sqrt R)$，采用全局粗界 $\|p\|_\infty\lesssim\ell$、$\|\nabla p\|_\infty\lesssim\ell^2$ 即可。对 $(P_A+p)AY^2$ 和 $(P_A+p)Y^3$，将 $|AY^2|\lesssim b^2\langle r\rangle$、$|Y^3|\lesssim b^3\langle r\rangle^3$ 及其一阶导数界积分至 $8R$，得到
$$
 C b^2(1+\ell R^{3/2}+\ell^2R^{5/2}),\qquad
 C b^3(1+R^{3/2}+\ell R^{7/2}+\ell^2R^{9/2}).
$$
最后，$(P_A+p)[C(A+q+iY)-C(A+iY)]$ 在本球内只需 $r\sim R$ 的一壳，此处 $|q|\lesssim br, |q'|\lesssim b$。三次差的梯度范数乘势后至多 $C(R^{-2}+\ell)R^{1/2}(b/R+b^2R+b^3R^3)$；势梯度因 $r\le8R\ll\ell^{-1}$ 也被 $C(R^{-2}+\ell)/R$ 吸收。这完成 $r\le8R$ 上的 $O(s^{-17/12})$ 估计。

## 物理外区的首阶抵消

取 $L=\ell R\asymp\sqrt\tau$。当 $\rho\ge8L$ 时，实际物理场逐点等于
$$
v=ih+\tau D+e,\qquad e=\tau[(\rho^2+\tau^4)^{-1/2}-1/\rho].
$$
对固定正整数 $k\le3$ 及 $k=0$，有 $|\nabla^k e|\lesssim \tau^5\rho^{-3-k}$，$|\nabla^k\partial_\tau e|\lesssim \tau^4\rho^{-3-k}$，均由显式公式或均值定理得到。设 $V=P(|v|^4)$。由泡势 $|P_A|\lesssim\langle r\rangle^{-2}$、$|\nabla P_A|\lesssim\langle r\rangle^{-3}$ 以及上节得到的 $p$ 之界，换回物理变量给出
$$
 |V-P_0|\lesssim\tau^2(1+\rho^{-2}),\qquad
 |\nabla(V-P_0)|\lesssim \tau^2(1+|\log\tau|+\rho^{-3})
 \quad(\rho\ge8L).
$$
这是因为 $G/\ell^2=O(\tau^2(1+|\log\tau|))$；$V=\ell^{-1}(P_A+p)(x/\ell)$。$P_0,\nabla P_0$ 自身全局有界。

在这个区域将 $E=-iv_\tau+\Delta v+VC(v)$ 写成
$$
 E=\tau\Delta D+\Delta e-i e_\tau+i(V-P_0)h^3+
   V[C(ih+\tau D+e)-C(ih)] .
$$
利用的等式正是 $D=\Delta h+P_0h^3$。在 $0<\rho\le\delta$，$D=1/\rho+6d+O(\rho^3)$，余项可求三阶导数。所以 $\nabla\Delta D$ 在 $\rho>0$ 平方可积，原点的分布项位于外区之外。$\nabla(\Delta e-i e_\tau)$ 在该外区 $L^2$ 为 $O(\tau^5 L^{-9/2}+\tau^4 L^{-5/2})=O(\tau^{11/4})$。在 $8L\le\rho\le D_1$，$h=O(\rho)$ 且 $\nabla h=O(1)$，$T_1=\tau D+e$ 与其梯度为 $O(\tau/\rho)$、$O(\tau/\rho^2)$。因 $\tau/\rho\lesssim\rho$，该处的三次差受 $C\tau\rho$ 控制，其梯度受 $C\tau$ 控制。乘以 $V$ 或对势微分不损失这一 $L^2$ 阶，因为 $|V|+|\nabla V|\lesssim1$ 于此处。$\nabla[(V-P_0)h^3]$ 在同一区域为 $O(\tau^2(1+|\log\tau|))$。在 $\rho>D_1$ 仅剩 $e$ 和 $V C(e)$，以上势界及 $e$ 的可积点态衰减适用。因此物理外部满足 $\|\nabla E\|_{L^2(\rho\ge8L)}\lesssim\tau$；在泡坐标下为 $O(\ell^2\tau)=O(s^{-5/3})$。与上一节合并即证明全空间估计。终端展开及有限质量依旧，因为实核变化只有 $(m-\ell P_0(0))\chi_R X+m^2\chi_RT$，它在重标度能量中的代价 $O(\ell^2\sqrt R\log(2R))$，物理 $L^2$ 代价 $O(\ell^3 R^{3/2}\log(2R))$。

应用上一轮的 [冻结传播估计](https://github.com/penghongzhong/HBL/blob/df385f3938411dd5b6f41df068ebc670339240b4/verification/HBL_QUADRATIC_FROZEN_PROPAGATION_20261208_CN.md)，同一残差诱导的冻结后向修正在 $\dot H^1$ 中为 $O(s^{5/4-17/12})=O(s^{-1/6})$。原方程的运动背景传播与非线性误差控制仍需证明。

## 补全截断之间的实常数后达到 $s^{-5/3}$

**加强定理。** 以 $H_0=H(0)=6d=X_\infty P_0(0)$ 记已经由辐射确定的真实常数。把上面的 $U$ 改为
$$
 U_{\mathrm c}=A+iY+q+w,\qquad
 w=\ell H_0(1-\chi_R-d_R).
$$
只改动 $R\le r\le8R$ 的实部。相应的物理场仍具有前述两条终端展开、有限质量和同一终端辐射，而且满足
$$
 \|\mathcal F_b(U_{\mathrm c})\|_{\dot H^1_y}\lesssim s^{-5/3},\qquad
 \|E_{\mathrm c}(T-\tau)\|_{\dot H^1_x}\lesssim\tau,qquad
 \int_{T-\tau}^T\|E_{\mathrm c}(t)\|_{\dot H^1_x}\,dt\lesssim\tau^2 .
$$

首先可将中心矩的微分估计改成 $|s\partial_s(m-\ell P_0(0))|\lesssim\ell^2$。先扣除 $P(z_0^4)(0)=\ell P_0(0)$。在 $2R$ 内 $s\partial_s(Y-z_0)$ 为 $O(b)$，$s\partial_sY$、$s\partial_s z_0$ 为 $O(b\langle r\rangle)$。所以 $s\partial_s(Y^4-z_0^4)$ 的中心矩为 $O(b^4 R^4)$。$2W^2 Y(s\partial_s Y)$ 为 $O(b^2)$ 且支于 $D_1/\ell$；剩下的 $q$ 项用前文相同的 $O(\ell^3+\ell r^{-3})$ 上界，每求一次 $s\partial_s$ 保持该界，$r>D_1/\ell$ 处其导数为零。积分使余项为 $O(\ell^2)$。因此
$$
 |mX_\infty-\ell H_0|+|s\partial_s(mX_\infty-\ell H_0)|\lesssim\ell^2.
$$

其次，将新的实截断 $w$ 置入原密度计算。其支集上 $|w|+r|w'|\lesssim\ell$、$|A+q|\lesssim R^{-1}$ 及 $|Y|\lesssim bR$。因 $bR\asymp R^{-1}$，附加四次密度的绝对值和一阶导数至多 $C\ell R^{-3},C\ell R^{-4}$，球上卷积核积分为 $O(R)$。所以总势和势梯度增加量至多 $C\ell R^{-2},C\ell R^{-3}$。势的第一项是 $O(s^{-5/3})$，故 $(p-m)A^3$ 及其梯度的上述估计保留（这里的 $p$ 取新的真实密度增量）；外区物理势的两条界也保留。三次因子的附加改变量因 $|q+w|+r|(q+w)'|\lesssim br$ 在其支集上成立，仍由前文一壳估计 $O(s^{-23/12})$ 控制。原外区 $\rho\ge8L$ 的场未改变，物理残差依然为 $O(\tau)$。

接着在球 $r\le8R$ 把 $\Delta(q+w)$ 与实核静态展开的拉普拉斯交换子合并。直接用
$$
 q+w=\ell H_0(1-\chi_R)+\ell d_R(H(\ell y)-H_0).
$$
第一阶的 $m X\Delta\chi_R$ 现成为
$$
[m(X-X_\infty)+(mX_\infty-\ell H_0)]\Delta\chi_R .
$$
已知 $X-X_\infty=O(r^{-1}\log r)$、$X'=O(r^{-2}\log r)$、$X''=O(r^{-3}\log r)$ 于远端；最后一条由径向方程代回得到。该项与 $2m\nabla\chi_R\cdot\nabla X$ 的梯度范数至多
$$
C |m|R^{-5/2}\log(2R)+C\ell^2 R^{-3/2}.
$$
外侧 $(1-\chi_R)W^3$ 有 $O(R^{-5/2})$ 梯度界。原先一次非局部交换子的内势由截尾 $W^3X$ 控制，势与其导数分别为 $O(R^{-2}),O(R^{-3})$，故贡献为 $O(|m|R^{-2})=O(s^{-5/3})$。外部乘子 $(1-\chi_R)W^3$ 乘的整个势 $P(W^3 X)$ 及其一阶导数依次为 $O(r^{-2}\log r),O(r^{-3}\log r)$，梯度范数比此前的粗界更小。$\nabla\Delta[\ell d_R(H(\ell y)-H_0)]$ 在此球上的范数至多 $C\ell^4 R^{3/2}$，源于 $H(\rho)-H_0=O_3(\rho^3)$。二阶截断误差 $m^2R^{-1}$ 及三阶余项 $|m|^3\sqrt R M^7$ 都是 $O(s^{-5/3})$。故球内全部静态实部和 $\Delta(q+w)$ 的总梯度界满足加强定理的阶。

再将 $T_b(A-W+q+w)$ 四项合并。改写为对以下各项施加 $T_b$：
$$
 m\chi_R(X-X_\infty)+(mX_\infty-\ell H_0)\chi_R+\ell H_0
       +\ell d_R(H(\ell y)-H_0)+m^2\chi_R T .
$$
$T_b(\ell H_0)$ 的空间梯度恒为零。$\|\nabla[\chi_R(X-X_\infty)]\|_2+\|\nabla\Lambda[\chi_R(X-X_\infty)]\|_2$ 一致有界；将 $\chi_R$ 换成 $s\partial_s\chi_R$ 也有相应界，这是上面的 $r^{-1}\log r$ 及其一阶、二阶导数可积性的直接推论。因此其余四个运输项的球内梯度范数之和至多
$$ C\big(s^{-1}\ell+s^{-1}\ell^2\sqrt R+b\ell^4R^{7/2}
                         +s^{-1}\ell^2\sqrt R M\big)=O(s^{-5/3}). $$
$T_bY$ 和 $\Delta Y+3W^4Y+b\Lambda W$ 的原球内界为 $O(s^{-7/4}+\ell^{5/2})$，已足够。

最后需细化一个远区势差。$|A^4-W^4|\lesssim\ell\langle r\rangle^{-3}$，一阶导数多一幂。在 $|y-y'|<r/2$ 附近把导数移到源和光滑分割，在其余区域对核求导，得
$$ |P_A-P_W|+\langle r\rangle|\nabla(P_A-P_W)|
 \lesssim \ell\langle r\rangle^{-2}\log(2+r).$$
所以 $\nabla[(P_A-P_W)W^2Y]$ 的球内范数至多 $C\ell b=O(s^{-5/3})$。此前三次因子各项余下的界 $\ell b+\ell^2 b\sqrt R$、$b^2(1+\ell R^{3/2}+\ell^2 R^{5/2})$、$b^3(1+R^{3/2}+\ell R^{7/2}+\ell^2R^{9/2})$ 逐个代入原时钟均为 $O(s^{-5/3})$。$w$ 的能量大小为 $O(\ell\sqrt R)=O(s^{-5/12})$，物理 $L^2$ 大小为 $O(\ell^2 R^{3/2})=O(\tau^{7/4})$，不影响终端展开。这完成对同一全空间场的加强估计。

冻结传播定理对任意径向源给出 $O(s^{5/4-5/3})=O(s^{-5/12})$ 的后向修正。本节只使用真实同场残差和冻结传播；运动线性化和非线性余项仍有待控制。

## 该剖面的最优阶和下一外场系数

对本文最终的同一剖面，$s^{-5/3}$ 实际上也是下界。任取固定的正紧环带，$v_{\mathrm c}=ih+\tau D+e$ 在其上最终成立，且 $e=O_{C^3}(\tau^5)$、$V-P_0=O_{C^1}(\tau^2(1+|\log\tau|))$。直接取残差实部可见
$$
 \tau^{-1}\Re E_{\mathrm c}\longrightarrow F_1:=\Delta D+P_0 h^2D
 \quad\text{于该环带的 }C^1 .
$$
这是因为 $-i\partial_\tau v$ 在此处纯虚，实部的三次因子恰为 $[(\tau D+e)^2+h^2](\tau D+e)$。在 $0<\rho<\delta$，$P_0(\rho)=P_0(0)+O(\rho^2)$，所需残差可求三阶导数。因此
$$
 F_1(\rho)=\tfrac74 P_0(0)\rho+O(\rho^2),\qquad
 F_1'(\rho)=\tfrac74P_0(0)+O(\rho).
$$
两项的首项分别为 $\Delta[P_0(0)\rho^3/8]=(3/2)P_0(0)\rho$ 及 $P_0(0)(\rho/2)^2/\rho=P_0(0)\rho/4$。$P_0(0)>0$，在一个固定充分小的正环带上 $\|\nabla F_1\|_2>0$。故整个物理残差的能量范数 $\asymp\tau$，泡变量残差 $\asymp s^{-5/3}$。在保持当前 $h,D$ 并允许固定环带上加 $i\tau^2K$ 的展开中，更高阶残差要求 $2K+F_1=0$。即 $K=-(\Delta D+P_0h^2D)/2$，其零处首项为 $-(7/8)P_0(0)\rho$。此式指定下一外场时间系数，未将其计入本文全空间场。

## 同一残差的质量源与瞬时二次型比较

记 $F=\mathcal F_b(U_{\mathrm c})$。在泡变量中有
$$
 \|F\|_2\asymp s^{-1},\qquad \ell\|F\|_2\asymp s^{-5/3}.
$$
在 $r\le8R$，残差趋零于空间无穷，故 Sobolev 与球体积给 $\|F\|_{L^2(B_{8R})}\lesssim R\|\nabla F\|_2=O(s^{-7/6})$。在物理外区 $\rho\ge8L$，上面的显式 $E_{\mathrm c}$ 在 $L^2$ 中为 $O(\tau)$：$\Delta D$ 在去原点区域为平方可积函数，$\Delta e$ 与 $e_\tau$ 的范数至多 $C(\tau^5L^{-7/2}+\tau^4L^{-3/2})=O(\tau^{13/4})$，有界物理环带内的剩余项由 $C\tau$ 控制，$\rho>D_1$ 上 $V C(e)$ 亦平方可积。回到泡坐标乘以 $\ell$，故外部为 $O(\ell\tau)=O(s^{-1})$。固定正环带上 $\tau^{-1}\Re E_{\mathrm c}\to F_1\not\equiv0$ 给出同阶下界。因而质量校正能量的外力项满足 $|2\ell^2\Re\langle e,F\rangle|\le C(\ell\|e\|_2)s^{-5/3}$。

真实瞬时二次型的比较亦适用于加桥场。事实上 $|w|\lesssim\ell$ 且支于 $R\le r\le8R$，在那里 $\ell\lesssim W$；桥增加的势的一致范数为 $O(\ell R^{-2})$。因而 $u_1=\Re U_{\mathrm c}$ 仍满足 $|u_1|\lesssim W$、$|u_1-W|\lesssim\ell$，$Y$ 和总势仍满足前述界。局部 Hessian 乘法系数之差受 $C(\ell W^2+\ell^2)$ 控制。令 $C(v)=|v|^2v$，逐项展开得
$$
|C(U_{\mathrm c})-C(W)|\lesssim\ell W^2+\ell^{3/2}\mathbf1_{r<D_1/\ell};
$$
例如 $W^2|Y|\lesssim b$，$W Y^2\lesssim b\sqrt\ell$，$|Y|^3\lesssim\ell^{3/2}$。对后一个支于大球的乘子，乘 $f$ 的 $L^{3/2}$ 范数为 $O(\ell\|f\|_2)$。其与泡密度 $W^3\Re f$ 的交叉项用 $\|P(W^3\Re f)\|_2\lesssim\|W^3\Re f\|_{6/5}\lesssim\|\nabla f\|_2$ 及 Young 不等式，第一乘子与泡密度的配对由 HLS 受 $C\ell\|\nabla f\|_2^2$ 控制。局部项用 Hardy 控制。于是加桥后的真实 Hessian 满足
$$
|Q_{U_{\mathrm c}}(f)-Q_W(f)|\lesssim_\delta \ell\|\nabla f\|_2^2+\ell^2\|f\|_2^2.
$$
在截断阈值模的外尾配对中，$q+w$ 的支集起点是 $R$；原 $4R$ 改成 $R$ 仍给相同的 $O(R^{-3})$ 外尾界。
