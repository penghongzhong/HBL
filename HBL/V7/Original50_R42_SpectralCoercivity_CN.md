# R42｜原第50项：从历史真实谱隙直接推出双曲约束强制性

## 1. 直接复用已存在的实际径向算子

保持原三维 Hartree 方程、长度 L=(T−t)^2、原50项编号。历史 HBL/WeightedVolterraAPlusCoercivity.lean 的 weightedVolterraAPlus_tail_coercive 给出真实半线径向梯度坐标中的 22/35 谱隙；HBL/WeightedVolterraAMinus.lean 给出 4/5。Original10PhysicalRoot.lean、PhysicalPhaseHessian.lean 已建立实际物理积分与这些坐标形式的识别（须以对应编译及语义审计为准）。
记 Q 为两通道实际 Hessian 的坐标形式（物理形式等于4πQ），B 为其对称双线性极化，||x||²=||u||²+||v||²。d0、d1 为历史实际转移 sine 模式。零模切片 X0 由实通道与 d1 正交、虚通道与 d0 正交定义。设 a(x)=<d0,u>，则已经有
Q(w)≥g||w||²，g=22/35，w∈X0且a(w)=0。
不需假定转移模式完备；旧证明以 Bessel 不等式控制未展开的分量。

## 2. 定量转移：一个负向量足够

令 n∈X0 为任一真正负向量，δ=−Q(n)>0，R=||n||²。a(n)≠0，否则正谱隙与负性矛盾。对任意 x∈X0 取
k=a(x)/a(n)，w=x−kn。
则 w∈X0，a(w)=0。令 e=B(x,n)，由双线性得
Q(w)=Q(x)−2ke−δ k²，
Q(x)+2e²/δ=Q(w)+δk²+2ke+2e²/δ≥g||w||²+(δ/2)k²。
最后一步是 (δk+2e)²≥0。
又 ||x||²≤2||w||²+2Rk²。取
c=min(g/2, δ/[4(1+R)])>0，
得到
Q(x)≥c||x||²−(2/δ)|B(x,n)|²。
这一步只用真实算子已有正谱隙和任一负向量，不用新的弱紧性反证或抽象不定内积谱定理。Lean 新 theorem r42_negative_direction_coercivity 直接对 historical weightedVolterraAPlus/AMinus 的实际输入 Hilbert 空间证明它，而不是把正谱隙重新列成假设。

## 3. 回接第50项原双曲投影

若 R14 的真实 Hamilton 特征对 JH e±=±ω e± 已构造，且
B_phys(e±,e±)=0，B_phys(e+,e−)=c_*<0，
取 n 为 e++e− 的临界梯度零模正交余项（实空间正交去除 ΛW、iW）。减去零模不改变 Hessian 的任何配对，故物理 Q_phys(n)=2c_*<0。
y±=B_phys(q,e∓)/c_*。因此 B_phys(q,n)=c_*(y++y−)。对 q 的零模正交余项 h，恢复共同物理因子4π和梯度坐标等距后，第二节直接给
Q_phys(h)≥c ||∇h||₂²−C(|y+|²+|y−|²)。
这正是 R14 第14节及 R41 射击所需的强制性。原稿采用“弱极限、核和紧扰动反证”得到该式；这里完全替换该步。注意实际 Hamilton 特征对存在性、L²/H^k 正则性及物理投影微分式仍须独立证明和 Lean 实现；此处的负性不是对实际特征对已构造的断言。

## 4. 严格状态

R40 编译成功。R41 首次编译的标量表达式、结构字段、绝对值解析与反向导数规范化错误已经提交修订（CI 48750640199）。R42 新代码仍待实际 CI。历史修订稿49/50不变；未宣告真实近似场、能量微分估计或最终存在性无条件闭合。
