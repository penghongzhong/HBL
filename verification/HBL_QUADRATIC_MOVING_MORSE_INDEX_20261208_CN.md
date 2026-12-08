# 二次集中轨道的径向 Hessian 恰有三个负方向

设 $P=(3/\pi^2)|\cdot|^{-2}*$、$N(u)=P(|u|^4)|u|^2u$。沿用[已构造的有限质量近似场](https://github.com/penghongzhong/HBL/blob/df385f3938411dd5b6f41df068ebc670339240b4/verification/HBL_ONE_ORBIT_QUADRATIC_RATE_APPROXIMATION_20261208_CN.md)，写 $W=(1+r^2)^{-1/2}$、$Z=\Lambda W=W/2+rW'$、$\ell=(3s)^{-2/3}$、$b=2\ell^{3/2}$、$R=\sqrt s$。固定充分小的物理截断半径 $\delta$，终端辐射 $ih$ 和 $c=\ell P(h^4)(0)>0$ 与前文相同。所有内积和维数均取实数域。这里证明一个纸面定理，适用于上述一阶实核近似场，也适用于[二阶实核校正的近似场](HBL_QUADRATIC_SECOND_CORRECTION_20261208_CN.md)。

**定理。** 对充分大的 $s$，真实瞬时 Hessian $L_U=-\Delta-DN(U)$ 在径向 $L^2(\mathbb R^3;\mathbb C)$ 上恰有三个负特征值（按重数计），记为 $\lambda_1\le\lambda_2\le\lambda_3<0$。一个负方向保持在离开零的固定距离处。另两个满足
$$
  -C_\delta\ell^2\le\lambda_2\le\lambda_3\le-k_\delta\ell^2,\qquad k_\delta>0.
$$
因此后两者的绝对值在重标度时间 $s$ 上可积。这里的特征值属于实自伴能量 Hessian。Hamilton 演化还含 $-iL_U$、尺度漂移以及随 $s$ 变化的子空间，其传播范数不由这三条特征值直接决定。

## 全空间比较

本文中的谱值与特征方向限于径向子空间，泡的平移导数不在该子空间内。

记 $C_U=|U|^2U$、$m_U(f)=\Re(\overline{C_U}f)$、$B(a,d)=\int aP(d)$。真实二次型为
$$
 Q_U(f)=\|\nabla f\|_2^2-
 \int P(|U|^4)\{ |U|^2|f|^2+2[\Re(\bar U f)]^2\}-4B(m_U(f),m_U(f)).
$$
$B$ 是非负型（Riesz 核的傅里叶乘子为正），并由 $L^{3/2}\times L^{3/2}$ 控制。固定 $s$ 时，上述势相对自由型紧：局部乘法系数有界、趋零，可用空间紧截断与 Rellich 定理；$C_U\in L^2$ 可用光滑紧支逼近，$f\mapsto C_U f$ 从 $H^1$ 到 $L^{3/2}$ 紧。因此负谱由有限重离散特征值组成，唯一可能的负谱聚点为零。

用 $U=A+q+iY$ 的显式公式，记 $u_1=A+q$。有 $|u_1|\le C W, |u_1-W|\le C_\delta\ell$、$|Y|\le C_\delta\min(b\langle r\rangle,\sqrt\ell)\mathbf1_{r<D/\ell}$，可取任意固定 $D>2\delta$。$P_U=P(|U|^4)$ 满足 $\|P_U-P_W\|_\infty\le C_\delta\ell$，其中 $P_W=3W^2$。对二阶实核，新增量为 $O(\ell^2\log(2R))$，同样满足这些界。于是
$$
 |Q_U(f)-Q_W(f)|\le C_\delta(\ell\|\nabla f\|_2^2+\ell^2\|f\|_2^2).\tag{1}
$$
具体而言，局部矩阵乘法系数的差有界于 $C_\delta(\ell W^2+\ell^2)$。在含 $Y$ 的项中使用 $|WY|\lesssim b$，另用 $P_WY^2\lesssim b^2$。Hardy 不等式控制 $W^2|f|^2$ 的积分。对于非局部增量，有
$$
 |C_U-C_W|\lesssim_\delta \ell W^2+\ell^{3/2}\mathbf1_{r<D/\ell}.
$$
可按这个点态上界将 $m_U-m_W$ 拆成两个可测项。由 Hölder，其 $L^{3/2}$ 范数合计至多 $C\ell(\|\nabla f\|_2+\|f\|_2)$。对与 $m_W$ 的交叉项，第一项按 HLS 至多 $C\ell\|\nabla f\|_2^2$，第二项用 $\|P(W^3\Re f)\|_2\lesssim\|W^3\Re f\|_{6/5}\lesssim\|\nabla f\|_2$，再用 Young 不等式吸收 $\ell^{3/2}\|f\|_2\|\nabla f\|_2$，得到 (1)。

## 余维一的下界与负方向数上界

在实 $\dot H^1$ 中取 $f\perp W$。分解 $f=a Z+i dW+\eta$，$\eta\perp\{W,Z,iW\}$。其中 $\langle Z,W\rangle_{\dot H^1}=0$ 由尺度不变性得到。由同方程的径向谱强制性及 $L_WZ=L_W(iW)=0$，
$$
Q_W(f)=Q_W(\eta)\ge c_0\|\nabla\eta\|_2^2 .
$$
这里使用 Li–Liu–Tang–Xu 的命题 2.13，对泡的归一化只需常幅度调整及固定伸缩。[原论文](https://arxiv.org/html/2310.14646v2#S2.SS6)

在泡坐标半径为 $M$ 的球内，$\|aZ+i dW\|_2\gtrsim \sqrt M (a^2+d^2)^{1/2}$，对所有充分大的 $M$ 一致成立，因为 $rW\to1$、$rZ\to-1/2$。而 $\|\eta\|_{L^2(B_M)}\lesssim M\|\nabla\eta\|_2$。选择 $M=\epsilon/\ell$，先取足够小的固定 $\epsilon=\epsilon_\delta$，再取充分大的 $s$，代入 (1) 即得
$$
 Q_U(f)\ge (c_0/2)\|\nabla\eta\|_2^2-C_\delta\ell^2\|f\|_2^2 .\tag{2}
$$
极小极大原理给第二个谱值的所述下界。另由临界 Sobolev、HLS 与乘积展开，在有界 $\dot H^1$ 球上有 $|Q_u(f)-Q_w(f)|\lesssim\|u-w\|_{\dot H^1}\|\nabla f\|_2^2$。上轮终端展开给 $\limsup_{s\to\infty}\|U-W\|_{\dot H^1}\le\|h\|_{\dot H^1}=O(\delta^{3/2})$。因此固定足够小的 $\delta$，$Q_U$ 在 $\{W,Z,iW\}^{\perp_{\dot H^1}}$ 上严格正且强制。与 $H^1$ 相交后该空间余维至多三，故负方向至多三个。

## 阈值能量的一阶系数

$X$ 表示已核验的 $L_+X=W^3$ 的径向代表，$X(\infty)=X_\infty=-\pi/8$，$X'=O(\log(2+r)/r^2)$，$X''=O(\log(2+r)/r^3)$ 于无穷。考虑真实内区幅度首修正 $cX$ 和常单极 $c$ 对局部方程 $\Delta A+N(A)+cA^3$ 的一阶线性化。在虚、实通道分别将 Hessian 的系数记为 $V_-,V_+$。下面只在 $c=0$ 展开系数；无须在全空间把不衰减的 $W+cX$ 代入四次卷积。由相位协变性或直接用 $L_+X=W^3$ 算得
$$
 V_-W=-L_-X,\qquad L_-=-\Delta-3W^4 .
$$
实通道 $V_+Z=-D^2N(W)[X,Z]-3W^2 Z$。以 $g_\alpha(y)=\alpha^{1/2}g(\alpha y)$ 记伸缩。线性化的齐性给
$L_{+,W_\alpha}X_\alpha=\alpha W_\alpha^3$。对 $\alpha$ 在 1 处求导，得到 $V_+Z=W^3-L_+\Lambda X=L_+(X-\Lambda X)$。相应卷积全部含衰减的泡因子，可由径向导数界分内外区作控制收敛。利用 $L_-W=L_+Z=0$ 和 Green 公式，
$$
 \int W V_-W=4\pi X_\infty=-\frac{\pi^2}{2},\qquad
 \int Z V_+Z=\pi X_\infty=-\frac{\pi^2}{8}.\tag{3}
$$
例如 $\int W L_-X=4\pi\lim r^2(XW'-WX')=-4\pi X_\infty$。第二个边界项来自 $X-\Lambda X\to X_\infty/2$ 与 $r^2Z'\to 1/2$。零处边界项消失。非局部项交换自变量无边界贡献；$W^3Z=O(\langle r\rangle^{-4})$ 的势为 $O(\langle r\rangle^{-2})$，足以与 $O(W^3)$ 的另一密度绝对配对。

## 完整非局部型的三维负试验空间

取 $M=s^{1/3}<R$，$L=K/c$，其中 $K$ 为稍后选定的大常数。令 $f=\chi_L(aZ+i dW)$，$a^2+d^2=1$。先在泡上试验，因两模为核，$|Q_W(f)|\lesssim L^{-1}$。拉普拉斯型的截断差至多 $C\int(W^2+Z^2)|\nabla\chi_L|^2\lesssim L^{-1}$，实通道非局部截尾差受 $C\int_{r>L}W^3|Z|\langle r\rangle^{-2}\lesssim L^{-3}$ 控制。

现在证明一致的单侧比较
$$
 Q_U(f)\le Q_W(f)+c\,[a^2\pi X_\infty+d^2 4\pi X_\infty]+o_\delta(c).\tag{4}
$$
局部 Hartree 吸引型非负，故下界只须保留 $r<M$；被删去的参考泡局部型至多 $C M^{-3}=o(c)$。在这个球 $\chi_L=1, u_1=W+cX$。二阶近似场有额外 $O(\ell^2\log(2R))$。使用上轮的势界及静态四次展开，得到
$$
 P_U=P_W+c[4P(W^3X)+1]+O_\delta\big(\ell^2(\langle r\rangle+\log(2R))+cR^{-2}\big).
$$
对于 $\chi_R$ 截去的 $W^3X$ 势使用 $O(R^{-2})$；$W^2X^2$ 的势一致有界。在二阶场上 $m=c+O(\ell^2)$ 且 $|T|\lesssim\log(2R)$，故同一较粗界成立。展开 $P_U u_1^2(3a^2Z^2+d^2W^2)$ 即给两通道的局部一阶系数。误差由 $C_\delta\ell^2(1+\log(2R))^2$ 及 $O(cR^{-2})$ 控制，使用 $\int_{r<M}\langle r\rangle W^4\lesssim1+\log M$。含 $Y^2$ 的局部项非负，可在下界中舍去；有符号的混合项至多 $C b\int_{r<M}(W^2+\ell)W^2\lesssim b(1+\ell M)=o(c)$。一阶系数乘 $c$ 后可延伸到全空间，因其与 $Z,W$ 配对所得密度绝对可积。

对于非局部型，令 $m_0=a\chi_L W^3 Z$。正性给
$$
B(m_U,m_U)\ge B(m_0,m_0)+2B(m_0,m_U-m_0).
$$
这里 $|P(m_0)|\lesssim\langle r\rangle^{-2}$ 对 $L$ 一致。实部变分的主项为 $3c a\chi_L Z W^2\chi_R X$。$q$ 对此密度的影响经与 $P(m_0)$ 配对至多 $C R^{-3}$，因为 $q$ 支于 $r>4R$（加入常数衔接后 $q+w$ 支于 $r\ge R$），且 $|u_1|\lesssim W$。Taylor 二次余项为 $O_\delta(\ell^2(1+\log(2R)))$ 的积分。实通道中含 $Y^2$ 的密度有界于 $CW^2Y^2$，与该势配对至多 $Cb^2/\ell$。虚通道密度受 $C(W^3|Y|+W|Y|^3)$ 控制，相应积分至多 $C(b+b^3\ell^{-3})$，均为 $o(c)$。这两个界可直接在 $1<r<D/\ell$ 上用 $|Y|\lesssim br$ 积分，原点用有界性，支集外 $Y=0$。主项按控制收敛移去截断，正是 $D^2N(W)[X,Z]$ 的非局部型导数。与局部一阶项合并，得到 (3) 给出的 (4)。这里利用单侧性避免对物理远区势作无根据的渐近等式。

固定足够大的 $K$ 后，$Q_U(f)\le-k c$。同时 $\|f\|_2^2\lesssim L$，所以该二维试验空间上的 Rayleigh 商至多 $-k' c^2$。再取固定实径向光滑紧支 $g$ 使 $Q_W(g)<0$（可用 $W$ 的足够大半径光滑截断）。有 $Q_U(g)\le-k_0<0$；并且 $Q_U(g,\chi_L(aZ+i dW))=O_\delta(c)$。后者的参考泡项为 $O(L^{-3})$，因为 $g$ 紧支且 $L_WZ=L_W(iW)=0$。对其余项，局部配对在固定球，势与幅度各只差 $O(c+b)$；非局部配对中，$m_U(g)-m_W(g)$ 在该球是 $O(c+b)$，其势是 $O((c+b)\langle r\rangle^{-2})$。另一项 $m_U(f)-m_W(f)$ 与光滑紧支密度的势配对时，用上段同样的 $O(c)$ 估计。故可用
$2C c |\alpha|\sqrt{a^2+d^2}\le(k_0/2)\alpha^2+C'c^2(a^2+d^2)$
吸收交叉项。该三维空间的每个非零向量 Rayleigh 商均至多 $-k_\delta\ell^2$。结合 (2) 与余维三正性即得定理。

## 对时变误差能量的作用

式 (2) 表示，在去掉原有的一个负方向后，给能量加上 $C_\delta\ell^2\|f\|_2^2$ 就能控制误差到两个阈值模的 $\dot H^1$ 距离。尺度变换下，这个附加项正好是固定物理坐标的质量范数平方。

进一步，若 $e_s=-i L_U e-b\Lambda e+F$ 且 $e,F$ 具有相应有限质量和正则性，则
$$
 \left|\frac{d}{ds}(\ell^2\|e\|_2^2)-2\ell^2\Re\langle e,F\rangle_{L^2}\right|
 \lesssim_\delta \ell^2\|e\|_{\dot H^1}^2 .
$$
因为 $\ell_s=-b\ell$ 与 $\Re\langle e,\Lambda e\rangle=-\|e\|_2^2$ 正好抵消。自由项的配对纯虚，非线性项用 Hessian 势部分在 $\dot H^1\times\dot H^1$ 的一致有界性，分别以 $e,ie$ 试验即可。这给出质量校正在真实线性演化中的可积系数；还须同时控制随时间变化的横向能量、负方向及真正的非线性余项。


上述结论也适用于质量和能量校准后的轨道。常数衔接只在 $R\le r\le8R$ 增加实数 $O(\ell)$，其引起的势变化一致为 $O(\ell R^{-2})$。固定物理环带的校准量在泡坐标支于 $r\asymp_\delta \ell^{-1}$，场的变化为 $O(\sqrt\ell\,\tau^2)=O(\ell^{3/2})$，势的变化为 $O(\ell\tau^2)=O(\ell^2)$。因此适用于 (1) 的所有点态界仍成立。式 (4) 的内球尚未触及这些环带，实通道远区密度的变化可用同一 $O(R^{-3})$ 界，虚通道使用同一 $Y$ 上界。这就保留了三维负试验空间以及余维三的强制性。