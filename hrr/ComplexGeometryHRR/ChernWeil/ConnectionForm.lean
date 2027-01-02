module

public import ComplexGeometryHRR.ChernWeil.SmoothEmbedding
public import ComplexGeometryHRR.ChernWeil.VectorFrame
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

/-!
# Connection forms of a complex linear connection

The derivative of a smooth section, read through a smooth family of linear maps from the fibers, is
a smooth one-form. For a bundle embedded as a direct summand the derivative of a section is
expressed by the derivatives of the sections given by the vectors of the ambient space.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti AtiyahSinger Bundle Filter
open scoped Bundle Manifold ContDiff Topology

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {M : Type} [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ, F) ∞ M]
  {E : M → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [TopologicalSpace (TotalSpace G E)]
  [FiberBundle G E] [VectorBundle ℂ G E]
  [VectorBundle ℝ G E] [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)]

variable (cov : CovariantDerivative 𝓘(ℝ, F) G E)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (L : SmoothFiberMap (F := F) (G := G) E W)

/-- The derivative of a section, read through a family of linear maps from the fibers. -/
def covariantRough (σ : ∀ x, E x) : RoughForm 𝓘(ℝ, F) M W 1 := fun x ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ _ W (0 : Fin 1) (LinearMap.toContinuousLinearMap
    (𝕜 := ℝ) (E := F)
      (((L.toLinear x).restrictScalars ℝ).comp (cov σ x).toLinearMap))

omit [IsManifold 𝓘(ℝ, F) ∞ M] [VectorBundle ℂ G E] [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)]
  [FiniteDimensional ℂ G] [VectorBundle ℝ G E] in
theorem covariantRough_apply (σ : ∀ x, E x) (x : M) (v : Fin 1 → TangentSpace 𝓘(ℝ, F) x) :
    covariantRough cov L σ x v = L.toLinear x (cov σ x (v 0)) := rfl

omit [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)] [FiniteDimensional ℂ G] [VectorBundle ℂ G E] in
/-- The derivative of a smooth section, read through a smooth family of maps, is smooth. -/
theorem isSmoothForm_covariantRough [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {σ : ∀ x, E x}
    (hσ : ∀ x, SmoothSectionAt (F := F) (G := G) E σ x) :
    IsSmoothForm 𝓘(ℝ, F) ∞ (covariantRough cov L σ) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  have h := (‹CovariantDerivative.ContMDiffCovariantDerivative cov ∞›.contMDiff).contMDiff
    (σ := σ) (fun y _ ↦ (hσ y).contMDiffWithinAt)
  let e := trivializationAt F (TangentSpace 𝓘(ℝ, F) : M → Type) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  have hX : ContMDiffAt 𝓘(ℝ, F) ((𝓘(ℝ, F)).prod 𝓘(ℝ, F)) ∞ (fun y ↦ (⟨y, e.symmL ℝ y (v 0)⟩ :
      TotalSpace F (TangentSpace 𝓘(ℝ, F) : M → Type))) x := by
    refine (e.contMDiffAt_section_iff hx).mpr ?_
    refine (contMDiffAt_const (c := v 0)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    refine (congrArg (fun w ↦ (e ⟨y, w⟩).2) (e.symmₗ_apply (R := ℝ) hy (v 0))).trans ?_
    exact congrArg Prod.snd (e.apply_mk_symm hy (v 0))
  have h' := (h x (Set.mem_univ x)).contMDiffAt Filter.univ_mem
  exact L.smooth _ x (h'.clm_bundle_apply hX)

/-- The smooth form of a smooth section. -/
def covariantForm [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] {σ : ∀ x, E x}
    (hσ : ∀ x, SmoothSectionAt (F := F) (G := G) E σ x) : SmoothForm 𝓘(ℝ, F) M W 1 :=
  ⟨covariantRough cov L σ, (isSmoothForm_covariantRough cov L hσ).mem_smoothBundleForms⟩

omit [IsManifold 𝓘(ℝ, F) ∞ M] [FiniteDimensional ℝ F] [FiniteDimensional ℂ G] in
/-- A product of a smooth complex function and a smooth section is smooth. -/
theorem smoothSectionAt_smul {σ : ∀ x, E x} {x : M}
    (hσ : SmoothSectionAt (F := F) (G := G) E σ x) {g : M → ℂ}
    (hg : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ g x) :
    SmoothSectionAt (F := F) (G := G) E (fun y ↦ g y • σ y) x := by
  let e := trivializationAt G E x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt G E x
  refine (smoothSectionAt_iff e hx).mpr ?_
  have hc : ContDiff ℝ ∞ fun p : ℂ × G ↦ p.1 • p.2 :=
    (isBoundedBilinearMap_smul (𝕜 := ℝ) (A := ℂ) (E := G)).contDiff
  refine (hc.contMDiff.contMDiffAt.comp x (hg.prodMk_space
    ((smoothSectionAt_iff e hx).mp hσ))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact (e.linear ℂ hy).map_smul (g y) (σ y)

/-- A connection is complex linear if it commutes with complex scalars. The condition
`IsComplexLinearConnectionOn` of the index library is not used, because it is stated only for
manifolds modeled on `EuclideanSpace ℝ (Fin n)`. -/
def IsComplexLinear : Prop :=
  ∀ (σ : ∀ x, E x) (x : M), MDifferentiableAt 𝓘(ℝ, F) ((𝓘(ℝ, F)).prod 𝓘(ℝ, G))
    (fun y ↦ (⟨y, σ y⟩ : TotalSpace G E)) x → ∀ (c : ℂ) (v : TangentSpace 𝓘(ℝ, F) x),
      cov (fun y ↦ c • σ y) x v = c • cov σ x v

omit [IsManifold 𝓘(ℝ, F) ∞ M] [FiniteDimensional ℝ F] [FiniteDimensional ℂ G] in
/-- The Leibniz rule for complex functions. -/
theorem cov_complex_smul (hc : IsComplexLinear cov)
    {σ : ∀ x, E x} {x : M} (hσ : SmoothSectionAt (F := F) (G := G) E σ x) {g : M → ℂ}
    (hg : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) g x) (v : TangentSpace 𝓘(ℝ, F) x) :
    cov (fun y ↦ g y • σ y) x v = g x • cov σ x v + mvfderiv 𝓘(ℝ, F) g x v • σ x := by
  have hs : MDifferentiableAt 𝓘(ℝ, F) ((𝓘(ℝ, F)).prod 𝓘(ℝ, G))
      (fun y ↦ (⟨y, σ y⟩ : TotalSpace G E)) x :=
    hσ.mdifferentiableAt (by simp)
  have hI : MDifferentiableAt 𝓘(ℝ, F) ((𝓘(ℝ, F)).prod 𝓘(ℝ, G))
      (fun y ↦ (⟨y, Complex.I • σ y⟩ : TotalSpace G E)) x :=
    (smoothSectionAt_smul hσ (contMDiffAt_const (c := Complex.I))).mdifferentiableAt (by simp)
  have hre : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ) (fun y ↦ (g y).re) x :=
    (Complex.reCLM.differentiableAt.mdifferentiableAt).comp x hg
  have him : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ) (fun y ↦ (g y).im) x :=
    (Complex.imCLM.differentiableAt.mdifferentiableAt).comp x hg
  have hf : (fun y ↦ g y • σ y) = (fun y ↦ (g y).re) • σ +
      (fun y ↦ (g y).im) • fun y ↦ Complex.I • σ y := by
    funext y
    change g y • σ y = ((g y).re : ℂ) • σ y + ((g y).im : ℂ) • Complex.I • σ y
    rw [smul_smul, ← add_smul, Complex.re_add_im]
  have H := cov.isCovariantDerivativeOnUniv
  rw [hf, H.add (hre.smul_section hs) (him.smul_section hI), H.leibniz hs hre, H.leibniz hI him]
  have hd := hg.hasMFDerivAt
  have hdre : mvfderiv 𝓘(ℝ, F) (fun y ↦ (g y).re) x v = (mvfderiv 𝓘(ℝ, F) g x v).re :=
    DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.hasMFDerivAt.comp x hd).mfderiv v
  have hdim : mvfderiv 𝓘(ℝ, F) (fun y ↦ (g y).im) x v = (mvfderiv 𝓘(ℝ, F) g x v).im :=
    DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp x hd).mfderiv v
  have hci : cov (fun y ↦ Complex.I • σ y) x v = Complex.I • cov σ x v :=
    hc σ x hs Complex.I v
  change ((g x).re : ℂ) • cov σ x v + (mvfderiv 𝓘(ℝ, F) (fun y ↦ (g y).re) x v : ℂ) • σ x +
    (((g x).im : ℂ) • cov (fun y ↦ Complex.I • σ y) x v +
      (mvfderiv 𝓘(ℝ, F) (fun y ↦ (g y).im) x v : ℂ) • Complex.I • σ x) = _
  rw [hdre, hdim, hci, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul,
    Complex.re_add_im, Complex.re_add_im]

section Sections

omit [IsManifold 𝓘(ℝ, F) ∞ M] [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)] [FiniteDimensional ℝ F]
  [FiniteDimensional ℂ G] [VectorBundle ℂ G E] in
/-- The derivative of a finite sum of smooth sections. -/
theorem cov_sum {κ : Type} (s : Finset κ) {t : κ → ∀ x, E x} {x : M}
    (ht : ∀ a, SmoothSectionAt (F := F) (G := G) E (t a) x) (v : TangentSpace 𝓘(ℝ, F) x) :
    cov (fun y ↦ ∑ a ∈ s, t a y) x v = ∑ a ∈ s, cov (t a) x v := by
  classical
  have H := cov.isCovariantDerivativeOnUniv
  induction s using Finset.induction_on with
  | empty =>
    have h0 : cov (0 : ∀ x, E x) = 0 := cov.zero
    exact DFunLike.congr_fun (congrFun h0 x) v
  | insert a s ha ih =>
    have hs : SmoothSectionAt (F := F) (G := G) E (fun y ↦ ∑ a ∈ s, t a y) x :=
      ContMDiffAt.sum_section fun a _ ↦ ht a
    have hf : (fun y ↦ ∑ a ∈ insert a s, t a y) = t a + fun y ↦ ∑ a ∈ s, t a y := by
      funext y
      exact Finset.sum_insert ha
    rw [hf, H.add ((ht a).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)),
      Finset.sum_insert ha, ← ih]
    rfl

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (P : SmoothSummand (F := F) (G := G) E V)

/-- The derivatives of the sections given by the vectors of the ambient space. -/
def ambientDerivative (hc : IsComplexLinear cov) (x : M)
    (v : TangentSpace 𝓘(ℝ, F) x) : V →ₗ[ℂ] E x where
  toFun u := cov (fun y ↦ P.proj y u) x v
  map_add' u u' := by
    have hf : (fun y ↦ P.proj y (u + u')) = (fun y ↦ P.proj y u) + fun y ↦ P.proj y u' := by
      funext y
      exact map_add _ _ _
    rw [hf, cov.isCovariantDerivativeOnUniv.add ((P.smooth_proj u x).mdifferentiableAt (by simp))
      ((P.smooth_proj u' x).mdifferentiableAt (by simp))]
    rfl
  map_smul' c u := by
    have hf : (fun y ↦ P.proj y (c • u)) = fun y ↦ c • P.proj y u := by
      funext y
      exact map_smul _ _ _
    rw [hf]
    exact hc _ x ((P.smooth_proj u x).mdifferentiableAt (by simp)) c v

omit [IsManifold 𝓘(ℝ, F) ∞ M] [FiniteDimensional ℝ F] [FiniteDimensional ℂ G] in
/-- The derivative of a section in terms of the derivative of its image in the ambient space. -/
theorem cov_eq (hc : IsComplexLinear cov) {s : ∀ x, E x} {x : M}
    (hs : SmoothSectionAt (F := F) (G := G) E s x) (v : TangentSpace 𝓘(ℝ, F) x) :
    cov s x v = P.proj x (mvfderiv 𝓘(ℝ, F) (fun y ↦ P.incl.toLinear y (s y)) x v) +
      ambientDerivative cov P hc x v (P.incl.toLinear x (s x)) := by
  let b := Module.finBasis ℂ V
  let c (a : Fin (Module.finrank ℂ V)) : V →L[ℂ] ℂ := (b.coord a).toContinuousLinearMap
  let f (y : M) : V := P.incl.toLinear y (s y)
  have hf : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ f x := P.incl.smooth s x hs
  let g (a : Fin (Module.finrank ℂ V)) (y : M) : ℂ := c a (f y)
  have hg (a) : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (g a) x :=
    ((c a).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp x hf
  have hb (u : V) : u = ∑ a, c a u • b a := (b.sum_repr u).symm
  have hse : s = fun y ↦ ∑ a, g a y • P.proj y (b a) := by
    funext y
    refine (P.proj_incl y (s y)).symm.trans ?_
    conv_lhs => rw [hb (P.incl.toLinear y (s y)), map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
  have hd (a) : mvfderiv 𝓘(ℝ, F) (g a) x v = c a (mvfderiv 𝓘(ℝ, F) f x v) :=
    DFunLike.congr_fun ((((c a).restrictScalars ℝ).hasFDerivAt (x := f x)).hasMFDerivAt.comp x
      (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v
  have h₁ : cov s x v = ∑ a, (g a x • cov (fun y ↦ P.proj y (b a)) x v +
      mvfderiv 𝓘(ℝ, F) (g a) x v • P.proj x (b a)) := by
    conv_lhs => rw [hse]
    rw [cov_sum cov _ (fun a ↦ smoothSectionAt_smul (P.smooth_proj (b a) x) (hg a))]
    exact Finset.sum_congr rfl fun a _ ↦ cov_complex_smul cov hc (P.smooth_proj (b a) x)
      ((hg a).mdifferentiableAt (by simp)) v
  rw [h₁, Finset.sum_add_distrib, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · conv_rhs => rw [hb (mvfderiv 𝓘(ℝ, F) (fun y ↦ P.incl.toLinear y (s y)) x v), map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (congrArg (· • P.proj x (b a)) (hd a)).trans
      (map_smul _ _ _).symm
  · conv_rhs => rw [hb (P.incl.toLinear x (s x)), map_sum]
    exact Finset.sum_congr rfl fun a _ ↦
      ((ambientDerivative cov P hc x v).map_smul (c a (P.incl.toLinear x (s x))) (b a)).symm

end Sections

section EndForms

variable {H F' N : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F' H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {k : ℕ}

/-- The endomorphism that sends one vector of a basis to a given vector and the others to zero. -/
def matrixColumn (a : Fin (Module.finrank ℂ V)) : V →L[ℝ] End V :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ)
    { toFun := fun w ↦ ((Module.finBasis ℂ V).coord a).toContinuousLinearMap.smulRight w
      map_add' := fun w w' ↦ by ext u; exact smul_add _ _ _
      map_smul' := fun c w ↦ by
        rw [real_smul_eq]
        ext u
        exact smul_comm _ (c : ℂ) w }
    ‖((Module.finBasis ℂ V).coord a).toContinuousLinearMap‖
    (fun w ↦ (ContinuousLinearMap.norm_smulRight_apply _ _).le)

/-- The form with values in the endomorphisms that is given by its columns. -/
def columnForm (φ : Fin (Module.finrank ℂ V) → SmoothForm I N V k) : SmoothForm I N (End V) k :=
  ∑ a, SmoothForm.mapCoeff (matrixColumn a) (φ a)

theorem columnForm_apply (φ : Fin (Module.finrank ℂ V) → SmoothForm I N V k) (x : N)
    (v : Fin k → TangentSpace I x) (T : V →ₗ[ℂ] V)
    (hT : ∀ a, (φ a).val x v = T (Module.finBasis ℂ V a)) (u : V) :
    (columnForm φ).val x v u = T u := by
  rw [columnForm, smoothForm_sum_apply, sum_apply]
  conv_rhs => rw [← (Module.finBasis ℂ V).sum_repr u, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, hT, map_smul]
  rfl

end EndForms

end IndexInterop.ChernWeil
