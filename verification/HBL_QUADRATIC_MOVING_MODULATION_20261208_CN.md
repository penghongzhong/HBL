# 同一运动 Hartree 剖面的两条切向、调制估计与二次能量恒等式

取二次集中近似解笔记中的同一径向场 $U$，记 $E=\dot H^1_{\rm rad}(\mathbb R^3;\mathbb C)$ 为实 Hilbert 空间。沿用 $\ell=(3s)^{-2/3}, b=2/(3s),R=\sqrt s$，$G=i(\partial_s+b\Lambda)U+\Delta U+N(U)$。所有常数允许依赖固定终端辐射。以下均为纸面结论。

## 两个实际时变线性化的切向

定义 $D_b=\partial_s+b\Lambda$ 和 $\mathscr L_U K=iD_bK+\Delta K+DN(U)K$，其中 $DN$ 对复场取实 Fréchet 导数。置
$$
 K_1=iU,\qquad K_2=-3\Lambda U-6s U_s .
$$
相位对称性严格给出 $\mathscr L_U K_1=iG$。物理时空缩放保持爆破时刻 $T$，在同一重标度时钟中写成
$$
 U_a(s,y)=a^{-3/2}U(a^{-6}s,a^{-3}y),\qquad
 \mathcal F_b(U_a)(s,y)=a^{-15/2}G(a^{-6}s,a^{-3}y).
$$
这两式直接由 $b(a^{-6}s)=a^6b(s)$、临界 Hartree 的齐性和拉普拉斯缩放得到。对 $a$ 在 1 处微分，
$$
 \mathscr L_U K_2= -3(5/2+y\cdot\nabla)G-6sG_s.
$$
两条切向的真实源均满足 $\|\mathscr L_U K_j\|_E\lesssim s^{-4/3}$。原单位长泡在两列中的贡献分别是 $iW,-3\Lambda W$；原辐射 $i\sqrt\ell h(\ell y)$ 在两列中的贡献分别为 $-\sqrt\ell h(\ell y)$ 和 $i\sqrt\ell (\Lambda h)(\ell y)$。因此切向含有实际的辐射变化。

**残差加一次尺度微分的估计。** 记 $\mathcal D=-6s\partial_s-3r\partial_r$。这里用到 $\|\nabla \mathcal D G\|_2\lesssim s^{-4/3}$。以下核对该额外微分，并不从 $\|G\|_E$ 的不等式直接对参数求导。

1. 对 $s,\ell,b,c,R$ 的任一固定幂，$s\partial_s$ 只乘固定常数。对 $\chi(r/R),d_R$，微分后仍为同一尺度的固定截断或壳函数。在 $r\ll1/\ell$，$r\partial_r$ 与 $s\partial_s$ 保留 $r^m$ 的幂次。在固定物理截断层，则把导数转为物理变量 $x\cdot\nabla_x$。$J=Wk-r/4$ 在 $r\ge1$ 到四阶满足 $|\partial_r^j J|\lesssim r^{-j}$，由显式公式逐次求导。对 $H=D-|x|^{-1}$，近零 $H=6d+O_4(|x|^3)$，远处 $H=-1/|x|$；在近零的记号中第 $j$ 阶径向导数为 $O(|x|^{3-j})$。这由 $P(h^4)$ 的至四阶局部有界导数得到，因 $h^4$ 的至四阶弱导数紧支有界。特别地 $\nabla\Delta(x\cdot\nabla H)\in L^2$。
2. 静态单极 $L_+X=W^3$ 的截断误差须先用精确方程写成 $(1-\chi_R)W^3$、拉普拉斯交换子和两个 Riesz 截断交换子，再作用 $\mathcal D$。在壳 $r\sim R$，原有 $|X^{(j)}|\lesssim r^{-j}$ 的界延伸到 $j=3$：微分径向方程一次，使用 $|\nabla P(W^3X)|\lesssim1$ 和 $W^3=O(r^{-3})$ 即得。原点一侧 $X'=O(r),\ X''=O(1)$；同一微分方程给 $rX'''=O(1)$，足够使用。而对于 $P$, $r\partial_r P(f)=P(f)+P(r\partial_r f)$；这是齐次阶 $-2$ 的核在三维的缩放。$\mathcal D$ 与 $\nabla$ 的交换子只是常数倍的 $\nabla$。所以截断交换子保持原先两组 $L^\infty$ 势、势梯度界。静态二阶 Taylor 余项逐项用乘积律，$X_R$ 变为 $r\partial_rX_R$ 时仍满足相同的零阶与一阶衰减界。因此静态余项仍为 $O(c^2+cR^{-3/2})$。
3. 虚线性项在 $r\le R$ 必须先按 $(\Delta+3W^4)B_1=-\Lambda W$ 抵消。$6d\ell^{5/2}$ 经 $\mathcal D$ 仍为局部空间常数，故求梯度为零。在 $R<r<\delta/\ell$，先组合 $1/(2r)+3W^4r/4+\Lambda W=O(r^{-3})$，其至二阶导数逐次多衰减一幂。运算后核区、过渡及外侧各保持原有 $O(\ell^2+bR^{-3/2})$ 界。运输项 $D_b z_0=0$ 与单极修正 $D_b(c\chi_RX)$ 也在精确化简后才求导。
4. 势 $p=P(|U|^4-A^4)$ 的关键差先减 $c$。自由辐射一项为 $\ell[P(h^4)(\ell y)-P(h^4)(0)]$，施 $\mathcal D$ 后新增 $\ell(x\cdot\nabla P(h^4))(x)$，$x=\ell y$。该量的绝对值至多 $C\ell^2 r$，梯度至多 $C\ell^2$，因固定势及其前二阶导数在无穷具有相应核衰减。对密度 $Y^4-z_0^4,\ A^2Y^2$ 以及外部 $q$ 所产生的四次差，按乘积律和第 1 项后，$\mathcal D$ 保持各壳的密度与密度梯度界。求空间梯度时所需二阶径向因子满足 $|\nabla(r\partial_rY)|\lesssim b$，$|\nabla(r\partial_r q)|\lesssim\ell/r$（在 $q$ 的物理有界支撑段），$|\nabla(r\partial_r A)|\lesssim\langle r\rangle^{-2}$。因此 $|\mathcal D(p-c)|\lesssim\ell^2\langle r\rangle,\ |\nabla\mathcal D p|\lesssim\ell^2$。用同一卷积恒等式，$P_A-P_W$ 的 $W^{1,\infty}$ 差仍为 $O(c)$，而 $P_A$ 保持 $r^{-2}$、梯度 $r^{-3}$ 的外侧界。
5. 至此真实非线性中扣去静态量和线性虚部后的所有项，仍在每个二进壳应用相同乘积律。特别是外侧三次差所用的上界 $C(m^{-2}+\ell)m^{1/2}(b/m+b^2m+b^3m^3)$ 在施 $\mathcal D$ 后只改变常数。以上各估计都是先在同一场上微分再按区域积分；估计区间的端点没有作为乘子参加求导。加和即得所需额外尺度微分界。上述证明还给出 $\|K_1\|_E+\|K_2\|_E\lesssim1$，直接看剖面公式亦可。

## 实际调制坐标

令 $\omega(u,v)=\int\operatorname{Im}(\bar u v)\,dy$，只对紧支测试或可积的配对使用此记号。取固定平滑非负截断 $\chi$，在 $[0,1]$ 为一，在 $[2,\infty)$ 为零。选取充分小的固定 $\epsilon>0$，设 $\rho=\epsilon\sqrt s$，定义
$$
 T_i z=\rho^{-1}\omega(z,\chi_\rho K_i),\qquad M_{ij}=T_i K_j,\quad
 \Psi=M^{-1}T,\quad a=\Psi z,\quad V(s)=\operatorname{span}_{\mathbb R}(K_1,K_2).
$$
存在 $s_0$，对 $s\ge s_0$，$M$ 可逆且 $\|M^{-1}\|\lesssim1$。若
$$
 z_s=\mathscr A_s z+f,\qquad
 \mathscr A_s=i(\Delta+DN(U))-b\Lambda ,
$$
则在每个有界区间上，以下对强解成立，并在连续能量解的光滑逼近极限下以积分形式成立：
$$
 |a'(s)|\lesssim
 s^{-3/4}\operatorname{dist}_E(z,V(s))
 + s^{-13/12}|a(s)|+s^{1/4}\|f(s)\|_E .
$$
特别是两个调制系数自身的系数在终端半线上绝对可积。这里保留 $\operatorname{dist}_E(z,V(s))$，须由其它估计控制其演化。

**非退化。** 在 $r\le2\rho<R$，$K_1=iW+e_1,K_2=-3\Lambda W+e_2$，其中 $|e_j|\lesssim (c\rho+b\rho^2+\ell^{5/2}\rho^3)\langle r\rangle^{-1}$。这使用 $q=0$、$Y=bB_1+d\ell^{5/2}r^2$。误差为 $O(\epsilon^2)+o_s(1)$。矩阵 $M$ 反对称。其非对角元素在符号及因子 $3$ 外，等于 $\rho^{-1}\int\chi_\rho W\Lambda W$ 加 $O(\epsilon^2)+o_s(1)$。主积分趋于 $-2\pi\int_0^2\chi(r)dr$。取小 $\epsilon$ 即得一致可逆性。在同一球内 $|s\partial_s K_j|\lesssim\langle r\rangle^{-1}$，由显式核心系数求导，故 $\|M'\|\lesssim s^{-1}$。Hölder 给 $\|T\|_{E\to\mathbb R^2}\lesssim\rho^{1/2}$。

**截断与非局部交换子。** 设 $H_U=\Delta+DN(U)$；这是实 $L^2$ 配对下的对称算子。局部 Laplace 交换子在 $r\sim\rho$ 为 $O(\rho^{-3})$，因为 $|K_j|\lesssim1/r$、$|\nabla K_j|\lesssim r^{-2}$。它的 $L^{6/5}$ 界为 $O(\rho^{-1/2})$。定义 $g=|U|^2 U,\ d_j=\operatorname{Re}(\bar g K_j)$。非局部交换子除去因子 4 是
$$
 g[(1-\chi_\rho)P(\chi_\rho d_j)-\chi_\rho P((1-\chi_\rho)d_j)].
$$
对相位切向有 $d_1=0$。一般地，球内 $|d_j|\lesssim\langle r\rangle^{-4}$，所以 $|P(\chi_\rho d_j)|\lesssim\langle r\rangle^{-2}$。由 $\|g\|_2\lesssim1$ 及 $\|r^{-2}\|_{L^3(r>\rho)}\lesssim\rho^{-1}$，第一项为 $O(\rho^{-1})$。对 $r\le2\rho$，
$$
 |P((1-\chi_\rho)d_j)(r)|\lesssim \rho^{-3}+\ell.
$$
确实，$\rho\le r'\le4\rho$ 的核积分给 $O(\rho^{-3})$；$4\rho<r'<D_1/\ell$ 的核为 $O((r')^{-2})$，此段 $|d_j|\lesssim (r')^{-4}+\ell^4+b^4(r')^4$，径向积分至多 $C(\rho^{-3}+\ell)$。在 $r'>D_1/\ell$ 取 $D_1$ 严格大于物理截断半径，有 $|U|+|K_j|\lesssim1/r'$，其贡献 $O(\ell^3)$。由于球内 $\|\chi_\rho g\|_{6/5}\lesssim1$，第二项合成所需界。因而 $\|[H_U,\chi_\rho]K_j\|_{6/5}\lesssim\rho^{-1/2}$。

**对系数求导。** 将 $-i\mathscr L_U K_j$ 记作 $f_j$，则 $K_{j,s}=\mathscr A_sK_j+f_j$。分部积分给 $T_i'+T_i\mathscr A_s$ 的坐标中有 $(2b-\rho'/\rho)T_i$，其余由配对 $z$ 与下列量组成，每项带因子 $\rho^{-1}$：
$$
 \chi_\rho f_i,\qquad (\partial_s\chi_\rho+b y\cdot\nabla\chi_\rho)K_i,
 \qquad i[H_U,\chi_\rho]K_i
$$
（交换子符号随配对顺序；范数估计相同）。第二项的 $L^{6/5}$ 界为 $O(s^{-1}\rho^{3/2})=O(\rho^{-1/2})$。第一项由 Sobolev 得 $O(\rho^2s^{-4/3})=O(\rho^{-1/2})$。由此结合 $M'$ 上界，算子 $B=\Psi'+\Psi\mathscr A_s$ 在能量空间的连续延拓满足 $\|B\|\lesssim s^{-3/4}$。另一方面 $\Psi K_j$ 恒为第 $j$ 个单位向量，故真正的小系数是
$$
 BK_j=-\Psi f_j,\qquad |BK_j|\lesssim s^{1/4-4/3}=s^{-13/12}.
$$
对 $z$ 采用 $E$ 中对 $V(s)$ 的正交分解 $z=\sum a^E_jK_j+\eta$，$\|\eta\|_E=\operatorname{dist}_E(z,V(s))$。利用 $a^E=a-\Psi\eta$ 以及 $a'=Bz+\Psi f$，得所述不等式。该论证不要求任何固定投影与时变演化交换。

## 真实能量二次型的变化

令
$$
 \mathcal E(u)=\tfrac12\int |\nabla u|^2-\tfrac18\int P(|u|^4)|u|^4,
 \quad Q_s=\mathcal E''(U(s)).
$$
能量临界缩放保持 $\mathcal E$，因而
$$
 \mathcal E'''(U)[\Lambda U,z,z]+2Q_s[\Lambda z,z]=0 .
$$
对 $z_s=-iQ_s z-b\Lambda z+f$（作算子时 $Q_s=-\Delta-DN(U)$）得到恒等式
$$
 \frac{d}{ds}Q_s[z,z]=\mathcal E'''(U)[D_bU,z,z]+2Q_s[f,z].
$$
可先取光滑衰减状态与生成元域中数据，之后用 Sobolev、Hardy–Littlewood–Sobolev 和能量逼近解释积分式。临界能量是连续的实八次形式加二次项，故三阶导数在有界能量球上一致有界。剖面中 $D_b z_0=0$、$D_bW=b\Lambda W$；其余三项由单速率笔记的运输估计得 $\|D_bU\|_E\lesssim s^{-1}$。最终
$$
 |(Q_s[z,z])'|\lesssim s^{-1}\|z\|_E^2+\|f\|_E\|z\|_E.
$$
整个计算在实际 $U$ 上进行，$c(s)\sim s^{-2/3}$ 可能不绝对可积，却没有以 $c(s)\|z\|^2$ 的形式进入二次能量导数。由于 $Q_s$ 是不定二次型，这条恒等式仍需配合对双曲方向与余下能量距离的控制，才可导出全轨道后向估计和非线性存在性。

## 二阶实核版本

同一论证也适用于本轮二阶近似解，其唯一核心变动为 $A=W+m\chi_RX+m^2\chi_RT$，$m=P(|W+q+iY|^4-W^4)(0)$ 且 $L_+T=S_2,\ |T(r)|\lesssim\log(2+r)$。具体地，若 $G_2$ 是这条轨道的真实残差，尺度微分后也有
$$
 \|G_2\|_E+\|\mathcal D G_2\|_E\lesssim s^{-17/12}.
$$
补充核对如下。

- $m$ 的中心矩先分离 $P(z_0^4)(0)=\ell P_0(0)$，其余为 $Y^4-z_0^4$、$2W^2Y^2$、包含 $q$ 的密度增量。对 $s\partial_s$ 作用至两次，$z_0,Y$ 的上界仍是 $Cb\langle r\rangle$，其差在 $2R$ 内仍为 $O(b)$，$q$ 的物理有界段仍为 $O(\ell)$，$D_1/\ell$ 以外 $q=-1/r$。故积分账本不变，$(s\partial_s)^j(m-\ell P_0(0))=O(\ell^2)$，$j=0,1,2$。导数可先在紧的 $s$ 区间取统一支撑与可积尾部，再用支配收敛。
- 对 $T$ 的三阶导数，微分径向方程，用 $|S_2'|\lesssim\langle r\rangle^{-3}$、$T=O(\log(2+r))$ 和 $|\nabla P(W^3T)|\lesssim1$，得到 $T'''=O(r^{-3})$ 于无穷及 $r T'''=O(1)$ 于零。截断椭圆逆中先使用 $L_+T=S_2$，再施加 $\mathcal D$；交换子与 Taylor 三阶余项中每个新径向加权导数满足原相应上界，允许原来已有的 $\log^7(2R)$。差 $(1-\chi_R)S_2$ 还需 $r|S_2''|\lesssim r^{-3}$，由 $S_2$ 的四项公式，$|X^{(j)}|\lesssim r^{-j}$，以及对势在核奇点附近把导数移到密度得出。这保留 $O(|m|R^{-3/2}+m^2R^{-1}+|m|^3\sqrt R\log^7(2R))$ 的界。
- 势 $p$ 的精细梯度误差来自 $2W^2Y^2$ 的源导数 $Cb^2/\langle r\rangle$、截去核区外的 $r^{-3}$ 幂尾以及 $2(A^2-W^2)Y^2$。用 $r\partial_r P(f)=P(f)+P(r\partial_r f)$ 后，$\mathcal D$ 作用一次均保持这些精细密度和密度梯度界，包括 $G_{\rm pot}=\ell^3\log(2/\ell)+\ell R^{-3}+b^4R^3+\ell b^2R$。特别地 $\mathcal D[p-p_{\rm ref}]$ 在原点仍为 $O(\ell b^2R^2)$。固定径向势在中心的梯度为零，$(x\cdot\nabla)P_0$ 的梯度在中心也为零。故内区 $|\mathcal D(p-m)|\lesssim\ell^3r^2+G_{\rm pot}r+\ell b^2R^2$、$|\nabla\mathcal D p|\lesssim\ell^3r+G_{\rm pot}$；其余各单极和运输因子的尺度导数也具有原来的幂次。各乘积按前节所列先相消后微分。
- 在物理外区先用 $D=\Delta h+P_0h^3$ 写成二阶实核笔记中已抵消常数项的五项式。$\mathcal D$ 对物理函数作用成 $2\tau\partial_\tau+x\cdot\nabla$，另有重标度的固定常数系数。对首个 $\tau\Delta D$，$|x\cdot\nabla(\Delta D)|$ 的梯度在原点附近仍有界，因在 $|x|>0$ 的 $1/|x|$ 项调和而余项为常数加 $O_4(|x|^3)$。显式 $e=\tau[(|x|^2+\tau^4)^{-1/2}-|x|^{-1}]$ 用到第四阶空间导数以及第二阶时间导数，都由同一公式保留一阶尺度权。上条精细势界在外区保留 $V-P_0$ 及其梯度的原始幂次（对 $r\partial_rP_A$ 也用该卷积缩放律和两阶密度界）。其余乘积在离开原点后依次应用 Leibniz 律，故外侧物理梯度仍为 $O(\tau)$，对应重标度 $O(s^{-5/3})$。内区最慢项依旧为 $O(s^{-17/12})$。

两条切向取这条精细轨道本身。其球内点态界、矩阵非退化和 $\mathscr A_s$ 的截断交换子证明保持一致，只有受到切向源控制的系数有所改善。所得估计为
$$
 |a'(s)|\lesssim s^{-3/4}\operatorname{dist}_E(z,V(s))
       +s^{-7/6}|a(s)|+s^{1/4}\|f(s)\|_E.
$$
若用同一近似解的 $O(s^{-17/12})$ 残差作为 $f$，最后一项也为 $O(s^{-7/6})$。因而取终端归一化 $a(\infty)=0$ 时，两项直接可积，剩余的定量输入为 $\int_s^\infty\sigma^{-3/4}\operatorname{dist}_E(z(\sigma),V(\sigma))\,d\sigma$；并未证明此积分对非线性误差有限。

## 完整常数衔接后的同一轨道

取二阶实核笔记的最终场
$$
 U_{\rm c}=A+q+w+iY,\qquad w=\ell H_0(1-\chi_R-d_R),\quad H_0=6d.
$$
对本场有
$$
 \|\mathcal F_b(U_{\rm c})\|_E+\|\mathcal D\mathcal F_b(U_{\rm c})\|_E
       \lesssim s^{-5/3}.
$$
以下核查相比二阶实核所改进的几项的一次额外尺度导数。

1. 对时变矩已证 $(s\partial_s)^j(mX_\infty-\ell H_0)=O(\ell^2)$，$0\le j\le2$。这包含微分 $D_b(m\chi_R X)$ 所需的二阶导数。衔接函数 $w$ 及 $\mathcal Dw$ 均为尺度 $R$ 的环上函数，大小 $O(\ell)$，第 $k$ 阶空间导数是 $O(\ell R^{-k})$。所以它新增的密度以及该密度的 $\mathcal D$ 导数都在该环满足 $O(\ell R^{-3})$，空间梯度均为 $O(\ell R^{-4})$。相应势和势梯度仍为 $O(\ell R^{-2}),O(\ell R^{-3})$。其余势差的尖锐界见上节关于 $G_{\rm pot}$ 的论证。
2. 先用 $q+w=\ell H_0(1-\chi_R)+\ell d_R(H(\ell y)-H_0)$ 合并静态截断，再求 $\mathcal D$。第一阶出现的是 $m(X-X_\infty)$ 及 $mX_\infty-\ell H_0$。前者在 $r\sim R$ 满足 $|\partial_r^j(X-X_\infty)|\lesssim r^{-1-j}\log(2r)$ 对 $0\le j\le3$ 成立。之前给出的前三阶证明中，若要求锐化 $X'''$，在已微分的径向方程里用 $P(W^3X)=O(r^{-2}\log r)$ 以及 $(P(W^3X))'=O(r^{-3}\log r)$ 即得 $X'''=O(r^{-4}\log r)$。这两个势界由 $W^3X=O(r^{-3})$、源导数 $O(r^{-4})$ 及分区核积分得到。故 $\mathcal D$ 保留下式的梯度上界：
$$
 O\big(|m|R^{-5/2}\log(2R)+\ell^2 R^{-3/2}+|m|R^{-2}\big).
$$
$\ell d_R(H(\ell y)-H_0)$ 的三阶空间导数和一次 $\mathcal D$ 后的相应界都由 $H-H_0=O_4(|x|^3)$ 给出。二阶截断项只需前节的 $T'''$ 界；Taylor 余项有严格幂次余量，$|m|^3\sqrt R\log^7(2R)=o(s^{-5/3})$，新增一次尺度导数不改变其幂次。
3. 合并 $D_b(A-W+q+w)$ 再作 $\mathcal D$。$D_b(\ell H_0)$ 及其 $\mathcal D$ 仍为空间常数。$\chi_R(X-X_\infty)$ 在加入至两次 $r\partial_r$ 后梯度仍一致平方可积，因为远端的径向梯度最差 $O(r^{-2}\log r)$。因此运输项保持二阶实核笔记中 $O(s^{-1}\ell+s^{-1}\ell^2\sqrt R+b\ell^4R^{7/2}+s^{-1}\ell^2\sqrt R\log(2R))$ 的梯度量级。虚部的曲率常数在尺度微分后梯度仍为零；$J$ 的四阶界、$m''$ 与 $T'''$ 已在上文得到。
4. 新的 $r^{-2}\log(2+r)$ 势差也对 $\mathcal D$ 保持：$A^4-W^4$ 和其 $\mathcal D$ 都具有 $O(\ell\langle r\rangle^{-3})$ 的密度界，空间导数再多一幂，故相同卷积证明应用于这两者。由此 $\nabla\mathcal D[(P_A-P_W)W^2Y]$ 仍为 $O_{L^2}(\ell b)$。外部观测在物理固定时钟中用 $2\tau\partial_\tau+x\cdot\nabla$ 作用在已相消的物理五项式上：例如在 $|x|>0$，$(x\cdot\nabla)(\Delta D)$ 的梯度在零附近为 $O(1)$；显式 $e$ 可以直接微分至四阶空间或二阶时间。$V-P_0$ 的尖锐界至一次尺度导数由上面密度账本同时给出，径向 $x\cdot\nabla P_0$ 仍须与自由辐射势的同一导数先消去。$w$ 在该外区恒零，$w$ 对 $V-P_0$ 的影响已包括在第 1 点。故外部 $E$ 的物理梯度及其加权尺度导数均为 $O(\tau)$。内外所有项均达到所示 $s^{-5/3}$。

$K_1=iU_{\rm c},K_2=-3\Lambda U_{\rm c}-6s\partial_sU_{\rm c}$ 的对称恒等式原样成立。$w$ 在测试球 $r\le2\epsilon\sqrt s$ 内为零，外侧壳的大小 $O(\ell)$；故非退化、截断交换子与 $\|B\|_{E\to\mathbb R^2}$ 的各项界均保持。$\|D_bU_{\rm c}\|_E\lesssim 1/s$ 也继续成立，因新运输量 $\|D_bw\|_E\lesssim s^{-1}\ell\sqrt R$。限于实际两列时，现在有
$$
 |BK_j|\lesssim s^{1/4-5/3}=s^{-17/12}.
$$
以 $V_{\rm c}(s)=\operatorname{span}_{\mathbb R}(K_1,K_2)$ 记真实时变切向空间，最终得
$$
 |a'|\lesssim s^{-3/4}\operatorname{dist}_E(z,V_{\rm c}(s))
                 +s^{-17/12}|a|+s^{1/4}\|f\|_E .
$$
若 $f$ 取这条轨道在一阶实系统里的实际残差，其最后一项也为 $O(s^{-17/12})$，终端时间积分为 $O(s^{-5/12})$。二次能量恒等式在 $U_{\rm c}$ 上保持。实际线性化的正交距离以及非线性余项仍须获得独立估计。

## 原非线性方程的有限参数调制

上述两列来自原方程的一个实际二维对称群，故能将沿切向的全部非线性变化写进参数。固定本笔记最终的 $U_{\rm c}$，对 $p=(\theta,\alpha)$ 定义
$$
 U^p(s,y)=e^{i\theta-3\alpha/2}U_{\rm c}(e^{-6\alpha}s,e^{-3\alpha}y),\quad
 K^p_j=\partial_{p_j}U^p,\quad V^p=\operatorname{span}_{\mathbb R}(K^p_1,K^p_2).
$$
取 $\rho=\epsilon\sqrt s$ 如前，用 $K^p$ 定义 $T^p,M^p,\Psi^p,B^p$。在 $|p|\le p_0$ 的固定小球，这些系数与前述场有一致估计。事实上 $r'=e^{-3\alpha}r$、$s'=e^{-6\alpha}s$ 满足 $r'/\sqrt{s'}=r/\sqrt s$。两列的核心主项是同一尺度和相位变换后的 $iW,-3\Lambda W$，因此 $M^p$ 一致非退化。$\partial_pK_j^p$ 在测试球的绝对值也不超过 $C\langle r\rangle^{-1}$，这仅需显式核心中至二阶的尺度导数。特别地，
$$
 \|\partial_p\Psi^p\|_{E\to\mathbb R^2}\lesssim\sqrt\rho,
 \qquad |(\partial_p\Psi^p)K_j^{p'}|\lesssim1\quad(|p|,|p'|\le p_0).
$$
后一式以球内两行各自的 $C\langle r\rangle^{-1}$ 界积分即可；以及 $M^p,\partial_p M^p$ 的有界性。

设 $u$ 是相同重标度原方程的径向强解，允许在一阶演化式右端加入 $f_u\in E$。在时间 $s$ 上若 $\sqrt\rho\|u-U_{\rm c}\|_E$ 充分小，则在上述固定参数邻域中存在唯一 $p(s)$ 使 $\Psi^p(u-U^p)=0$。为证这一点，写 $\Gamma(p)=\Psi^p(u-U^p)$。因为 $\Psi^pK_j^p$ 为第 $j$ 个坐标向量，
$$
 \Gamma'(p)+I=(\partial_p\Psi^p)(u-U^p),\qquad
 \|\Gamma'(p)+I\|\lesssim \sqrt\rho\|u-U_{\rm c}\|_E+|p|.
$$
最后一项来自沿参数线段积分 $K_j^{p'}$，用上一个估计。取小 $p_0$ 和小邻域后，$p\mapsto p+\Gamma(p)$ 在以零为心、半径 $2|\Gamma(0)|$ 的球为压缩自映射，且在整个参数邻域至多有一个不动点。这给出 $|p|\lesssim\sqrt\rho\|u-U_{\rm c}\|_E$，以及沿时间的局部可微选择。

置 $\eta=u-U^p$，$d_*(s)=\operatorname{dist}_E(\eta,V^p)$。对 $\Psi^p\eta=0$ 微分并使用真实方程，
$$
 (I-(\partial_p\Psi^p)\eta)p'
   = B^p\eta +\Psi^p(f_u-f_p)
      +\Psi^p\big(i[N(U^p+\eta)-N(U^p)-DN(U^p)\eta]\big).
$$
其中 $f_p=-i\mathcal F_b(U^p)$ 是常参数背景的一阶演化源。左边矩阵由刚证的局部图条件一致可逆。在 $\Psi^p\eta=0$ 上，前面的距离估计给 $|B^p\eta|\lesssim s^{-3/4}d_*$。另外 $|\Psi^p f_p|\lesssim s^{-17/12}$。用 HLS $P:L^{3/2}\to L^3$、Sobolev $E\to L^6$ 及真实七次多项式展开，得到 $\|N(U^p+\eta)-N(U^p)-DN(U^p)\eta\|_{6/5}\lesssim\|\eta\|_E^2$，因本参数图中 $\|U^p\|_E+\|\eta\|_E$ 有界。$\|\chi_\rho K_j^p\|_6\lesssim1$，故 $\Psi^p$ 作用于这个非线性余项的绝对值至多 $C\rho^{-1}\|\eta\|_E^2$。同时因 $\Psi^p\eta=0$，对 $V^p$ 的能量正交分解给 $\|\eta\|_E\lesssim\sqrt\rho\, d_*$。合并即得
$$
 |p'|\lesssim s^{-17/12} + s^{-3/4}d_*+d_*^2+s^{1/4}\|f_u\|_E.
$$
在此式中没有未吸收的 $|p|^2$ 项。若一条归一化轨道满足 $p(\infty)=0$、$f_u=0$ 和 $d_*(s)\lesssim s^{-2/3}$，则两条参数方程均可直接从无穷远积分，给出 $p(s)=O(s^{-1/3})$。此结论是对运动误差的实际非线性调制估计；特定速率爆破解的构造还须证明相应的余空间衰减并选定双曲方向。

## 仅用到整个二维轨道的距离

还可消去上一节 $d_*^2$ 的一部分损失。选一个固定小参数球及其中有固定边界余量的闭子球，记
$$
 d_{\rm orb}(s)=\inf_{q\,{\rm 在闭子球}}\|u(s)-U^q(s)\|_E .
$$
在每个时刻有使下确界达到的 $q$；以下不对这个 $q$ 求导。只须 $\sqrt\rho\,d_{\rm orb}$ 充分小即可在 $q$ 的邻域为解取调制参数 $p$。事实上对于球内各 $p$，
$$
 \|\Gamma'(p)+I\|\lesssim \sqrt\rho\,d_{\rm orb}+|p-q|,\qquad
 |\Gamma(q)|\lesssim\sqrt\rho\,d_{\rm orb}.
$$
其证明是在 $u-U^p=(u-U^q)+(U^q-U^p)$ 中对后一项沿参数线段积分。故前节压缩映射可在以 $q$ 为中心、半径 $2|\Gamma(q)|$ 的球上作出，得到 $|p-q|\lesssim\sqrt\rho\,d_{\rm orb}$。邻域内这个解唯一；取足够小的固定参数球时，$\Gamma'(p)+I$ 在整个球也小于 $1/2$，所以不同近似标签给出同一根。沿时间局部求导时可保持参考中心固定，隐函数定理适用。这只要求到对称轨道的距离小，允许 $p$ 本身比 $s^{-1/4}$ 大。

令 $e=u-U^q$，取 $s$ 时刻的上述最优 $q$，并将它暂时视为固定标签。记 $\partial_s^0$ 为固定所有标签时的显式时间导数。对 $\Psi^p(u-U^p)=0$ 微分，以 $u=U^q+e$ 在**精确剖面 $U^q$** 处展开，逐项得到
$$
 (I-(\partial_p\Psi^p)(u-U^p))p'
  =\partial_s^0[\Psi^p(U^q-U^p)]
    +B^p e+\Psi^p[(\mathscr A_q-\mathscr A_p)e+i\mathcal R_q(e)+f_u-f_q],
$$
其中 $\mathcal R_q(e)=N(U^q+e)-N(U^q)-DN(U^q)e$。这里 $\mathscr A_q$ 表示在 $U^q$ 上的真实生成元，并且 $\|f_q\|_E\lesssim s^{-5/3}$。推导只代入 $u_s, (U^p)_s^0,(U^q)_s^0$ 的方程，故不需时间最优参数具有可微性。

按比较标签 $q$ 在 $q=p$ 处作 Taylor 展开。$\Psi^p K_j^p$ 恰等于固定单位向量，故一次项严格等于 $q-p$。余项的固定时间导数满足
$$
 |\partial_s^0[\Psi^p(U^q-U^p)]|\lesssim s^{-1}|q-p|^2 .
$$
其一致性来自两行截断配对：对参数线段上任一 $q'$，$K_i^p,\partial^2_{q_jq_k}U^{q'}$ 在 $r\le2\rho$ 为 $O(\langle r\rangle^{-1})$，它们的 $s\partial_s$ 导数同阶，归一化截断及 $M^{-1}$ 的 $s\partial_s$ 导数也有界。具体地，此处 $r'/\sqrt{s'}<1$，所以 $w=q_{\rm field}=0$，实核只含 $W+mX+m^2T$；对中心矩 $m$ 需至三次 $s\partial_s$，其估计仍由对 $Y^4-z_0^4$、$W^2Y^2$ 和含实外场的三类密度逐项微分给出，每一项在中心积分中仍有前文的可积上界。此处仅需 $(s\partial_s)^3m=O(\ell)$。空间尺度导数需要 $X,T$ 的至三阶径向界，已在前面核对。

$|B^p e|\lesssim s^{-3/4}d_{\rm orb}$。由有界能量球上的 Sobolev–HLS 乘积估计，$\|(\mathscr A_q-\mathscr A_p)e\|_{6/5}\lesssim |q-p|d_{\rm orb}$，$\|\mathcal R_q(e)\|_{6/5}\lesssim d_{\rm orb}^2$。两项投影都获得 $\rho^{-1}$，因 $\|\chi_\rho K_j^p\|_6\lesssim1$。据 $|q-p|\lesssim\sqrt\rho\,d_{\rm orb}$，第一项代价至多 $C\rho^{-1/2}d_{\rm orb}^2$；显式时间导数代价 $Cs^{-1}\rho d_{\rm orb}^2$ 更低。于是对于同一实际非线性方程有
$$
 |p'|\lesssim s^{-17/12}+s^{-3/4}d_{\rm orb}
             +s^{-1/4}d_{\rm orb}^2+s^{1/4}\|f_u\|_E .
$$
例如在无外力方程中，如果能构造满足 $d_{\rm orb}=O(s^{-5/12})$ 的轨道，则 $|p'|=O(s^{-13/12})$，参数有极限，$p(s)-p(\infty)=O(s^{-1/12})$。若以 $p(\infty)=0$ 归一化，则原二次集中长度的渐近常数为 1。一般有限极限 $p(\infty)=(\theta_\infty,\alpha_\infty)$ 对应集中长度 $e^{3\alpha_\infty}(T-t)^2$，终端相位和辐射也随同一对称变换变化。该回推基于每时刻以近轨道内点 $q$ 为中心的局部图，未假设 $s^{1/4}\|u-U^0\|_E$ 小。获得 $d_{\rm orb}$ 的实际非线性后向界仍是存在性步骤。

更一般地，在无外力时，若 $d_{\rm orb}(s)=O(s^{-\gamma})$ 且 $\gamma>3/8$，右端的三个幂次 $17/12,3/4+\gamma,1/4+2\gamma$ 均大于一，故参数收敛。与冻结修正的参照指数 $5/12$ 比较，可容许的严格幂损小于 $1/24$。此判据是充分条件。
