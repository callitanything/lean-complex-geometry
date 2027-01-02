module

public import ComplexGeometryHRR.ChernWeil.LineConnection
public import ComplexGeometryHRR.LineConvention
public import ComplexGeometry.Manifold.OneForm.Cohomology.RealDeRhamClass

/-!
# The curvature form represents the first Chern class of a holomorphic line bundle

On a compact complex manifold the first Chern form of every connection on a holomorphic line bundle
represents its first Chern class. For the Chern connection of a metric the form is the curvature
form divided by `2π`.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti ComplexGeometry ComplexGeometry.Singular AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open Filter TopologicalSpace
open ComplexGeometry.SurfaceAnalysis.Curvature
open scoped Bundle Manifold ContDiff Topology TauCeti.ComplexManifold

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (L : LineCocycle E M ι)

section Vector

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (P : SmoothSummand (F := E) (G := ℂ) L.bundleCore.Fiber V)

/-- The image of the frame vector of an index in the ambient space. -/
def frameVector (i : ι) (x : M) : V := P.incl.toLinear x ((lineFrame L i).symmₗ ℂ x 1)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [FiniteDimensional ℂ V] in
theorem frameVector_ne_zero {i : ι} {x : M} (hx : x ∈ L.domain i) : frameVector L P i x ≠ 0 := by
  intro h
  have h₁ := congrArg (fun u ↦ (lineFrame L i).linearMapAt ℂ x (P.proj x u)) h
  simp only [frameVector, P.proj_incl, map_zero] at h₁
  rw [(lineFrame L i).linearMapAt_symmₗ hx] at h₁
  exact one_ne_zero h₁

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [FiniteDimensional ℂ V] in
theorem frameVector_change {i j : ι} {x : M} (hi : x ∈ L.domain i) (hj : x ∈ L.domain j) :
    frameVector L P i x = L.factor i j x • frameVector L P j x := by
  rw [frameVector, frameVector, ← map_smul, ← map_smul]
  refine congrArg (P.incl.toLinear x) ?_
  refine (Function.LeftInverse.injective ((lineFrame L j).symmₗ_linearMapAt (R := ℂ) hj)) ?_
  refine Eq.trans ?_ ((lineFrame L j).linearMapAt_symmₗ hj _).symm
  rw [(lineFrame L i).symmₗ_apply hi, (lineFrame L j).coe_linearMapAt_of_mem hj]
  let w : ℂ := (lineFrame L i).symm x 1
  have hs : L.factor (L.indexAt x) i x * w = 1 :=
    congrArg Prod.snd ((lineFrame L i).apply_mk_symm hi 1)
  change L.factor (L.indexAt x) j x * w = L.factor i j x * 1
  rw [L.comp (L.indexAt x) i j x (L.mem_domain x) hi hj, mul_assoc, hs]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [FiniteDimensional ℂ V] in
theorem continuousOn_frameVector (i : ι) : ContinuousOn (frameVector L P i) (L.domain i) := by
  intro x hx
  have h := (P.incl.smooth _ x (smoothSectionAt_symm (F := E) (lineFrame L i) hx 1)).continuousAt
  refine (h.congr ?_).continuousWithinAt
  filter_upwards [(L.domain i).isOpen.eventually_mem hx] with y hy
  exact congrArg (P.incl.toLinear y) ((lineFrame L i).symmₗ_apply (R := ℂ) hy 1).symm

/-- The lines of the bundle in the ambient space. -/
def bundleLine : C(M, LineSpace V) where
  toFun x := linePoint (frameVector L P (L.indexAt x) x) (frameVector_ne_zero L P (L.mem_domain x))
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hi : Topology.IsInducing (Subtype.val : LineSpace V → End V) := ⟨rfl⟩
    refine hi.continuousAt_iff.mpr ?_
    have hx := L.mem_domain x
    have h₁ : ContinuousAt (frameVector L P (L.indexAt x)) x :=
      (continuousOn_frameVector L P _).continuousAt ((L.domain _).isOpen.mem_nhds hx)
    refine (ContinuousAt.comp (f := frameVector L P (L.indexAt x)) (g := lineProjection (V := V))
      (contDiffAt_lineProjection (frameVector_ne_zero L P hx)).continuousAt h₁).congr ?_
    filter_upwards [(L.domain (L.indexAt x)).isOpen.eventually_mem hx] with y hy
    change lineProjection _ = lineProjection _
    rw [frameVector_change L P hy (L.mem_domain y),
      lineProjection_smul (L.factor_ne_zero hy (L.mem_domain y))]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [FiniteDimensional ℂ V] in
theorem bundleLine_val {i : ι} {x : M} (hx : x ∈ L.domain i) :
    (bundleLine L P x).val = lineProjection (frameVector L P i x) := by
  change lineProjection _ = _
  rw [frameVector_change L P (L.mem_domain x) hx,
    lineProjection_smul (L.factor_ne_zero (L.mem_domain x) hx)]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
/-- The first Chern class of the cocycle is pulled back along the lines. -/
theorem indexChern_eq_bundleLine : indexChern L = singularCohomologyPullback ℤ (bundleLine L P) 2
    (HermitianProjectiveSpace.tautologicalChernRoot V) := by
  refine indexChern_eq_pullback L (bundleLine L P) (frameVector L P) (continuousOn_frameVector L P)
    (fun i x hx ↦ frameVector_ne_zero L P hx) (fun i x hx ↦ ?_)
      fun i j x hi hj ↦ frameVector_change L P hi hj
  rw [bundleLine_val L P hx, range_lineProjection (frameVector_ne_zero L P hx)]
  exact Submodule.mem_span_singleton_self _

/-- The trace class of the projection onto the bundle is the first Chern class. -/
theorem powerClass_bundleLine [CompactSpace M] (hV : 2 ≤ Module.finrank ℂ V) :
    powerClass P.projection P.projection_mul_self 1 = evenClass 1 (indexChern L) := by
  let q := bundleLine L P
  let g : C(M, End V) := ⟨fun x ↦ (q x).val, continuous_subtypeVal.comp q.continuous⟩
  have hg (x : M) : g x * g x = g x := (q x).property.1
  -- the image of the line projection is the image of the bundle
  have h1 (x : M) (w : ℂ) : P.incl.toLinear x ((lineFrame L (L.indexAt x)).symmₗ ℂ x w) =
      w • frameVector L P (L.indexAt x) x := by
    rw [frameVector, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
  have h₁ (x : M) : P.projection x * g x = g x := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    change P.projection x (lineProjection (frameVector L P (L.indexAt x) x) u) =
      lineProjection (frameVector L P (L.indexAt x) x) u
    rw [lineProjection_apply, map_smul]
    exact congrArg _ (congrArg (P.incl.toLinear x) (P.proj_incl x _))
  have h₂ (x : M) : g x * P.projection x = P.projection x := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    change lineProjection (frameVector L P (L.indexAt x) x) (P.projection x u) = P.projection x u
    have hu : P.projection x u = (lineFrame L (L.indexAt x)).linearMapAt ℂ x (P.proj x u) •
        frameVector L P (L.indexAt x) x := by
      rw [← h1, (lineFrame L (L.indexAt x)).symmₗ_linearMapAt (L.mem_domain x)]
      rfl
    rw [hu]
    exact lineProjection_self (frameVector_ne_zero L P (L.mem_domain x)) _
  have hl := pullback_universalPower_lines hV (fun _ : Fin 1 ↦ q)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) g hg (fun x ↦ by simp [g]) 0
  rw [powerClass_eq_pullback]
  refine (pullback_universalPower_eq ⟨P.projection, P.projection.contMDiff.continuous⟩ g
    P.projection_mul_self hg h₁ h₂ 1).trans (hl.trans ?_)
  rw [Fin.sum_univ_one, zero_add, pow_one, indexChern_eq_bundleLine L P]
  rfl

end Vector

variable [CompactSpace M] {L}

/-- **The first Chern form of a connection on a holomorphic line bundle represents the first Chern
class** `indexChern L` of the bundle. On a connected manifold this is the class of the exponential
sequence, by `index_chern_lift`. -/
theorem deRhamSingular_connectionChernForm_line
    (cov : CovariantDerivative 𝓘(ℝ, E) ℂ L.bundleCore.Fiber)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (hc : IsComplexLinear cov) :
    deRhamSingular E M 2 (Submodule.Quotient.mk (connectionChernForm cov hc 1)) =
      complexClass (indexChern L) := by
  obtain ⟨N, ⟨P⟩⟩ := exists_smoothSummand (F := E) (G := ℂ) L.bundleCore.Fiber
  have hV : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin (N + 2))) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have h := (evenDeRhamClass_connectionPowerForm cov hc P 1).trans (powerClass_bundleLine L P hV)
  have hi := congrArg (singularEvenCohomologyComponent ℂ M 1) h
  rw [evenClass, singularEvenCohomologyComponent_of] at hi
  rw [connectionChernForm, newtonForm_one]
  exact (singularEvenCohomologyComponent_of ℂ 1 _).symm.trans hi

/-- The curvature form of a metric as a closed form with complex values. -/
def complexCurvatureForm (a : Weight L) : complexClosedForms E M 2 :=
  ⟨SmoothForm.mapCoeff Complex.ofRealCLM a.form, by
    change mextDerivₗ 𝓘(ℝ, E) 2 (SmoothForm.mapCoeff Complex.ofRealCLM a.form) = 0
    rw [SmoothForm.mextDerivₗ_mapCoeff,
      (mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, E) _).mp a.closed, map_zero]⟩

/-- On a compact connected complex manifold the periods of the curvature form divided by `2π` are
the values of the first Chern class. -/
theorem period_complexCurvatureForm [ConnectedSpace M] (a : Weight L) (z : (chains M).cycles 2) :
    complexDeRhamPeriodEquiv E M 2 (Submodule.Quotient.mk
      ((2 * Real.pi : ℂ)⁻¹ • complexCurvatureForm a)) (cycleClass z) =
        (L.chernPeriods (cycleClass z) : ℂ) := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hψ : connectionChernForm (lineChernConnection a) (isComplexLinear_lineChernConnection a) 1 =
      (2 * Real.pi : ℂ)⁻¹ • complexCurvatureForm a :=
    Subtype.ext (connectionChernForm_lineChernConnection a)
  rw [← hψ]
  refine (cycleValue_deRhamSingular z _).symm.trans ?_
  refine (congrArg (cycleValue z) (deRhamSingular_connectionChernForm_line _ _)).trans ?_
  rw [cycleValue_complexClass, index_chern_lift]
  exact congrArg _ (L.kronecker_firstChernLift (cycleClass z))

/-- **The curvature form represents `2π c₁(L)`.** On a compact connected complex manifold the
periods of the real de Rham class of the curvature form of a metric on `L` are `2π` times the
values of the first Chern class. -/
theorem period_weight_form [ConnectedSpace M] (a : Weight L) (z : (chains M).cycles 2) :
    deRhamPeriodEquiv E M 2 (realDeRhamClass E M 2 ⟨a.form, a.closed⟩) (cycleClass z) =
      2 * Real.pi * L.chernPeriods (cycleClass z) := by
  let ψ := complexCurvatureForm a
  have h₁ := period_complexCurvatureForm a z
  have h₂ : complexDeRhamPeriodEquiv E M 2 (Submodule.Quotient.mk ψ) (cycleClass z) =
      (deRhamPeriodEquiv E M 2 (realDeRhamClass E M 2 ⟨a.form, a.closed⟩)
        (cycleClass z) : ℂ) := by
    have hre : complexClosedCoeff Complex.reCLM ψ = ⟨a.form, a.closed⟩ := by
      refine Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_))
      change (SmoothForm.mapCoeff Complex.reCLM (SmoothForm.mapCoeff Complex.ofRealCLM
        a.form)).val x v = _
      rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_mapCoeff,
        RoughForm.mapCoeff_apply]
      rfl
    have him : complexClosedCoeff Complex.imCLM ψ = 0 := by
      refine Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_))
      change (SmoothForm.mapCoeff Complex.imCLM (SmoothForm.mapCoeff Complex.ofRealCLM
        a.form)).val x v = _
      rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_mapCoeff,
        RoughForm.mapCoeff_apply]
      rfl
    refine (complexPeriodAddEquiv_mk 2 ψ (cycleClass z)).trans ?_
    rw [hre, him, map_zero, map_zero, AddMonoidHom.zero_apply, Complex.ofReal_zero, mul_zero,
      add_zero]
    rfl
  have h₃ : (Submodule.Quotient.mk ((2 * Real.pi : ℂ)⁻¹ • ψ) : ComplexDeRham E M 2) =
      (2 * Real.pi : ℂ)⁻¹ • Submodule.Quotient.mk ψ := rfl
  rw [h₃, (complexDeRhamPeriodEquiv E M 2).map_smul, AddMonoidHom.smul_apply, h₂, smul_eq_mul] at h₁
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h₄ := (inv_mul_eq_iff_eq_mul₀ hpi).mp h₁
  exact_mod_cast h₄

end IndexInterop.ChernWeil
