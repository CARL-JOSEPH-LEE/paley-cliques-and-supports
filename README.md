# 为什么能有九分之一，却不能有六分之一？

**Hexagon 英文预印本**　[Clique Densities and Eigenfunction Supports in Paley Graphs](https://hexagonmath.org/2612.12694v1)

[Zhongshu Li](https://hexagonmath.org/users/user_abbd0e08-0f77-45cf-b74a-f015d55821b1) · 2612.12694v1 · [阅读 PDF（22 页）](https://hexagonmath.org/pdf/2612.12694v1) · [下载 LaTeX 源码](https://hexagonmath.org/src/2612.12694v1) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.12694v1) · [引用信息](CITATION.cff)

在一个有 $q^2$ 个顶点的图里，两个不同顶点对应的有限域元素之差是立方元，就把它们连起来。设 $3\mid q+1$。最大的团有 $q$ 个点。一组两两相邻的顶点叫作团。如果再也添不进任何顶点，它就是**极大团**。它可以小得多。

当 $q$ 越来越大，极大团能占最大团的多大比例？**可以趋近于三分之一、九分之一、二十七分之一，却不可能趋近于六分之一。** 把立方换成任意固定的 $d$ 次幂，其中 $d\ge2$。让 $q$ 沿满足 $d\mid q+1$ 的奇素数幂趋于无穷，所有可能的极限恰好是

$$
1,\quad \frac{1}{d},\quad \frac{1}{d^2},\quad \frac{1}{d^3},\quad \ldots,\quad 0.
$$

李忠恕（Zhongshu Li） · [Our Goldbach 社区](https://www.goldbach.tech/)

[仓库版 PDF](manuscript/main.pdf) · [查看排版源文件](manuscript/main.tex) · [原问题第 123 页](https://personal.math.ubc.ca/~gerg/papers/downloads/DPRSSMCGPG.pdf#page=15) · [核对极限集证明](https://github.com/CARL-JOSEPH-LEE/paley-cliques-and-supports/blob/8fba35f1934efc50ea5c46d4cb6153fec230e807/QuadraticLimits.lean#L60-L100) · [核对联合支撑公式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights.lean#L487-L548)

## 原问题的难点在哪里？

取素数幂 $q$ 和整数 $d\ge 2$，要求 $d\mid q+1$。用 $\mathbb F_{q^2}$ 作顶点集，按非零 $d$ 次幂差连边，得到广义 Paley 图 $\mathrm{GP}(q^2,d)$。子域 $\mathbb F_q$ 是一条含 $q$ 个点的直线，也是一整个团。

[Martin 与 Yip](https://doi.org/10.1090/proc/17035) 在注 6.2 中说明了如何构造各个正比例。沿一条直线取点，再要求它们同时与线外的几个指定点相邻，每增加一个独立条件，留下的点数大约就除以 $d$。难点在于反过来想。**任意给出一个占正比例的极大团，凭什么断定它也来自这幅图景？**

本文解决了两位作者在猜想 6.4 后另行提出的平方阶逆问题。这里固定的是扩域次数二，幂指数 $d$ 可以任意选取。编号猜想 6.4 研究的图是 $\mathrm{GP}(q^d,d)$，两者只在 $d=2$ 时重合。本文也没有处理同段的 Peisert 图问题。

### 从一条直线到全部可能的比例

[先前的团空隙定理](https://hexagonmath.org/2612.12340v1) 控制了普通 Paley 图最大团之下的第一个空隙。[普通 Paley 图的密度谱定理](https://hexagonmath.org/2612.12551v1) 给出了 $d=2$ 时的全部极限。本文允许一般指数，并给出一个对指数与特征都统一的结论。

1. **找到直线。** 固定 $d$，考虑大小至少为 $\eta q$ 的团，其中 $\eta>0$ 固定。利用团内任意两点的幂差恒等式，在共轭点对上插值。一个低次曲线分支只要包含足够多的点，就只能是分式线性变换的图像。经过保持团与极大性的坐标变换，便得到一条含有很多团内点的直线。
2. **数清条件。** 两次使用二阶矩估计，先把线外点的数量控制到平方根量级，再压到常数量级。一对共轭点对直线施加同一个条件。若出现 $t$ 个不同的共轭类，则极大性使直线上的所有公共邻点都必须入团，团的大小是 $q/d^t+O_{d,\eta}(\sqrt q)$。
3. **让指数随图变化。** 设 $m=(q+1)/d\ge3$。把团中的两个点归一化为 $0,1$ 后，大小至少为 $2m-2$ 的极大团只有两种来源，即 $\mathbb F_q$ 和至多一个例外子域 $\mathbb F_{b^2}$。后者满足 $q=b^{2h+1}$、$h\ge1$、$b+1\mid m$ 和 $2m-2\le b^2$，大小至多为 $q^{2/3}$。这就解释了为什么不能简单地把所有大团都当作直线。

给定误差 $\delta>0$，只要 $q$ 足够大且 $m\ge3$，每个极大团的比例都在某个 $d^{-t}$ 的 $\delta$ 范围内，反过来每个 $d^{-t}$ 也都有极大团逼近。所需的 $q$ 的下界只依赖于误差。固定 $d$ 并沿满足条件的奇素数幂取极限，就得到开头的答案。

## 同一套计数方法还能解决什么？

回到普通 Paley 图。特征函数的**支撑**就是取值不为零的顶点集合。团问题问有多少点同时满足若干幂条件，支撑问题则要找出哪些点能避开若干圆，进而控制不同函数在交点上的抵消。两处都用到论文第 3 节的联合计数引理。

[Goryainov、Masley 与 Shalaginov 的问题 2](https://arxiv.org/pdf/2102.03822v3#page=2) 询问哪些特征函数具有最小支撑。对每个奇素数幂 $q$，两个非主特征空间的最小支撑都是 $q+1$，取等时支撑是一个范数圆。整体缩放后，圆上的正负号由范数一子群上的二次特征决定。这个分类可由 [Haemers 在 1991 年的几何论证](https://pure.uvt.nl/ws/files/996845/REGULAR_.PDF#page=5) 和 [Blokhuis 的最大团定理](https://doi.org/10.1016/1385-7258(84)90036-2) 推出。本文给出直接证明，并进一步确定下面两个量。

| 问题 | 精确答案 | 适用范围 |
| --- | --- | --- |
| 跳过最小支撑后，下一个可取的大小是多少？ | $2p-2$ | 所有素数 $p\ge5$ |
| 同一非主特征空间中，$r$ 个线性无关的特征函数最少合占多少个点？ | $r(p+2-r)$ | 固定 $r\ge1$，素数 $p$ 充分大 |

两行都在 $p^2$ 个顶点的图上成立，两个符号分别适用。例如，对充分大的素数 $p$，单个函数最少占 $p+1$ 个点，超过这个值就至少占 $2p-2$ 个点。两个线性无关的函数合起来最少占 $2p$ 个点，这又是另一个极值。

### 为什么还要引入第二个参数？

给图补上无穷远点，考虑正文定义的对称会议矩阵，固定一个特征值 $+p$ 或 $-p$。把支撑恰有 $p+1$ 个点、非零值为 $\pm1$ 的相应特征向量称为基本模式。一个空间的维数和容纳它所需的基本模式数可以不同。

固定 $k\ge1$，取充分大的素数 $p$。在选定的特征空间里考察所有 $r$ 维子空间。要求用基本模式的线性组合表示整个子空间时，至少需要 $k$ 个基本模式。此时最小联合支撑为

$$
k(p+2-k)-(k-r)(k-r+1),\qquad 1\le r\le k.
$$

取等构造在无穷远点取零。令 $k=r$，就得到表中的第二行。证明难在给整个子空间找出一份**共用的圆列表**。这一步把计数问题转化成了对交点和符号的分析。

## 论文与形式化证明对照

下表直接定位到固定提交的具体行。原始证明优先链接到 Goldbach 的公开记录，三个应用定理链接到本仓库。完整来源见 [来源说明](NOTICE)。论文第 8 节给出了同一份索引。

| 数学结论或步骤 | 证明位置 |
| --- | --- |
|一致双向逼近|[一致性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum.lean#L373-L410) · [大指数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum.lean#L298-L339) · [固定指数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum.lean#L169-L185)|
|平方阶逆问题|[极限集](https://github.com/CARL-JOSEPH-LEE/paley-cliques-and-supports/blob/8fba35f1934efc50ea5c46d4cb6153fec230e807/QuadraticLimits.lean#L60-L100) · [可取任意大阶](https://github.com/CARL-JOSEPH-LEE/paley-cliques-and-supports/blob/8fba35f1934efc50ea5c46d4cb6153fec230e807/QuadraticLimits.lean#L34-L55)|
|两种最小支撑|[空隙](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/81da0d00df19b25258a491ef28a082b3b08c6a15/lean/Conjectures/ArxivProblems/PaleySupportGap.lean#L2001-L2047) · [端点](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/81da0d00df19b25258a491ef28a082b3b08c6a15/lean/Conjectures/ArxivProblems/PaleySupportGap.lean#L1327-L1376) · [两个最小值](https://github.com/CARL-JOSEPH-LEE/paley-cliques-and-supports/blob/8fba35f1934efc50ea5c46d4cb6153fec230e807/SecondSupport.lean#L11-L65)|
|两参数联合支撑|[分层公式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights.lean#L487-L548) · [下界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights.lean#L96-L139) · [构造](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights.lean#L469-L484)|
|仿射联合支撑|[对角线情形](https://github.com/CARL-JOSEPH-LEE/paley-cliques-and-supports/blob/8fba35f1934efc50ea5c46d4cb6153fec230e807/AffineWeights.lean#L41-L81) · [限制映射](https://github.com/CARL-JOSEPH-LEE/paley-cliques-and-supports/blob/8fba35f1934efc50ea5c46d4cb6153fec230e807/AffineWeights.lean#L9-L38)|
|例外子域|[分类](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/80052c0a4038500b0136f37ac04a6091349441b3/lean/Conjectures/ArxivProblems/GeneralizedPaleyStability.lean#L1202-L1279) · [唯一性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/80052c0a4038500b0136f37ac04a6091349441b3/lean/Conjectures/ArxivProblems/GeneralizedPaleyStability.lean#L1052-L1091) · [子域](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/80052c0a4038500b0136f37ac04a6091349441b3/lean/Conjectures/ArxivProblems/GeneralizedPaleyStability.lean#L925-L977)|
|纯幂插值|[成对纯幂](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/80052c0a4038500b0136f37ac04a6091349441b3/lean/Conjectures/ArxivProblems/GeneralizedPaleyStability.lean#L597-L651) · [插值](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/80052c0a4038500b0136f37ac04a6091349441b3/lean/Conjectures/ArxivProblems/GeneralizedPaleyStability.lean#L272-L362) · [分解](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/80052c0a4038500b0136f37ac04a6091349441b3/lean/Conjectures/ArxivProblems/GeneralizedPaleyStability.lean#L365-L388)|
|幂条件计数|[独立性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum/Torus.lean#L544-L587) · [辅助多项式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum/Torus.lean#L721-L789) · [上界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum/Torus.lean#L848-L888)|
|指定取值模式|[公共邻点](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum/Torus.lean#L1108-L1171) · [二次符号](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Patterns.lean#L61-L136)|
|稠密团中的关联|[关联](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum.lean#L56-L103) · [直线坐标](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum.lean#L121-L159)|
|秩估计|[行空间](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum/Interpolation.lean#L25-L123) · [标记点](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum/Interpolation.lean#L138-L170) · [埃尔米特插值](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f9c28ccd980e948512fae368988c79c3be4245ca/lean/Conjectures/ArxivProblems/PaleyDensitySpectrum.lean#L356-L426)|
|低次曲线|[曲线](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum/Interpolation.lean#L184-L282) · [二进制位](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum/Interpolation.lean#L613-L777) · [宽度](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum/Interpolation.lean#L1214-L1280) · [极点](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f9c28ccd980e948512fae368988c79c3be4245ca/lean/Conjectures/ArxivProblems/PaleyDensitySpectrum.lean#L766-L922)|
|分支刚性|[关系式](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum/Rigidity.lean#L339-L393) · [分类](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum/Rigidity.lean#L638-L677) · [次数控制](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum/Rigidity.lean#L690-L807)|
|极大团密度|[反演](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum/Geometry.lean#L132-L247) · [矩估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum/Torus.lean#L1257-L1316) · [实现](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum/Geometry.lean#L449-L530) · [三角形](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1c68f73f58e3b01f9bc1f00074676a7c204e560d/lean/Conjectures/ArxivProblems/PowerCliqueSpectrum.lean#L219-L266)|
|最小支撑分类|[邻接](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/81da0d00df19b25258a491ef28a082b3b08c6a15/lean/Conjectures/ArxivProblems/PaleySupportGap.lean#L1134-L1155) · [构造](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/81da0d00df19b25258a491ef28a082b3b08c6a15/lean/Conjectures/ArxivProblems/PaleySupportGap.lean#L1245-L1273) · [椭圆](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/81da0d00df19b25258a491ef28a082b3b08c6a15/lean/Conjectures/ArxivProblems/PaleySupportGap.lean#L1620-L1663)|
|稀疏关系|[矩形](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/81da0d00df19b25258a491ef28a082b3b08c6a15/lean/Conjectures/ArxivProblems/PaleySupportGap.lean#L386-L453) · [稀疏性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/81da0d00df19b25258a491ef28a082b3b08c6a15/lean/Conjectures/ArxivProblems/PaleySupportGap.lean#L567-L592) · [提升](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/81da0d00df19b25258a491ef28a082b3b08c6a15/lean/Conjectures/ArxivProblems/PaleySupportGap.lean#L1898-L1993) · [圆](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/81da0d00df19b25258a491ef28a082b3b08c6a15/lean/Conjectures/ArxivProblems/PaleySupportGap.lean#L1001-L1010)|
|射影模型|[降模](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Projective.lean#L98-L134) · [坐标](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Projective.lean#L213-L324) · [圆](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Projective.lean#L600-L660)|
|接触阶估计|[接触阶](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Components.lean#L455-L500)|
|寻找圆|[双次数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Components.lean#L764-L808) · [分支](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Components.lean#L837-L899) · [富圆](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Lifting.lean#L116-L164)|
|避开其他圆|[投影](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Patterns.lean#L334-L366) · [避开椭圆](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Patterns.lean#L435-L477) · [避开](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Patterns.lean#L534-L591)|
|提升至复数域|[强制取值](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Lifting.lean#L393-L516) · [余项](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Lifting.lean#L530-L588) · [提升](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Lifting.lean#L607-L682)|
|计数与取等|[等价类](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Counting.lean#L138-L196) · [抵消](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights/Counting.lean#L300-L365) · [相交构形](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights.lean#L255-L346) · [上界](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cc2d0241c2d7eacb94f79bf6528605d9edfe621f/lean/Conjectures/ArxivProblems/PaleyJointWeights.lean#L390-L402)|

正文中的指数 $d$、方向数 $m$ 在密度证明里常写为 $a,c$，在子域分类的最终陈述中则为 $m,d$。形式化把误差 $1/K$ 的估计清除分母后写成自然数距离不等式。联合支撑证明把一组基的逐点取值写成向量，所有取值张成整个坐标空间，等价于各个基函数线性无关。

## 本地复现

安装 [Lean 工具链管理器](https://lean-lang.org/install/) 和 Git 后，在仓库根目录运行以下命令。首次执行需要联网下载固定版本的依赖。首行的缓存用于节省数学库编译时间。

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
~~~

环境固定为 Lean 4.36.0 和 [此版本的数学库](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。复现时保留仓库中的依赖清单。审计覆盖 53 个证明模块，检查项目定理声明的传递公理依赖，包括私有和自动生成的声明。仅允许使用命题外延、经典选择和商类型的标准公理。若发现额外公理或模块数不符，审计会报错。

论文只有一个排版源文件。在仓库根目录运行 `tectonic manuscript/main.tex` 即可重新生成英文 PDF，也可使用 XeLaTeX 多次编译至交叉引用稳定。

## Paley 系列

| 篇次 | 研究问题 | 预印本 | 证明与复现 |
| --- | --- | --- | --- |
| 第一篇 | 超过临界大小的团为何能唯一补全为最大团？ | [间隙与唯一补全](https://hexagonmath.org/2612.12340v1) | [GitHub](https://github.com/CARL-JOSEPH-LEE/paley-clique-gap) |
| 第二篇 | 极大团与最大团的大小之比为何不能趋近三分之一？ | [极大团的密度极限](https://hexagonmath.org/2612.12551v1) | [GitHub](https://github.com/CARL-JOSEPH-LEE/paley-density-spectrum) |
| **第三篇（本文）** | 把平方换成更高次幂后，哪些比例可以出现？线性无关的特征函数的支撑并集最小有多大？ | [广义密度谱与联合支撑](https://hexagonmath.org/2612.12694v1) | 本仓库 |
| 第四篇 | 为什么 $q\ge 25$ 时第二档恰有两个轨道？第三档有多大？ | [临界团分类与第三档大小](https://hexagonmath.org/2612.13525v1) | [GitHub](https://github.com/CARL-JOSEPH-LEE/paley-clique-orbits) |

## 引用、署名与许可

论文于 2026 年 12 月 31 日在 Hexagon 公开。引用论文时请注明预印本编号 [2612.12694v1](https://hexagonmath.org/2612.12694v1)。引用 Lean 证明时请同时注明所用的提交版本。

作者为李忠恕。感谢 [Our Goldbach 社区](https://www.goldbach.tech/) 提供公开验证与存档基础设施。本工作主要借助人工智能进行数学探索、形式化、文献检索、撰写与修订。形式化验证覆盖所列数学命题，文献史与优先权判断需要独立核查。

完整引用信息见 [CITATION.cff](CITATION.cff)。Hexagon 预印本采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。仓库代码按 [Apache 2.0 许可证](LICENSE) 分发，原始证明来源和第三方许可见 [来源说明](NOTICE)。

## Palomar 核验版本

本分支将论文配套代码迁移到 Lean 模块系统。上文的历史链接、文件哈希及原样保留的说明均对应[迁移前的版本](https://github.com/CARL-JOSEPH-LEE/paley-cliques-and-supports/tree/6c15be61173c93bcf60b63e10662ebb2e9808b21)。

核验范围见[独立命题](Challenge.lean)、[证明入口](Solution.lean)和[来源与范围说明](formalization.yaml)。命题文件按核验规范留空。证明入口单独导入已证明的模块，不导入命题文件。

```sh
lake exe cache get
lake build Challenge Solution
```
