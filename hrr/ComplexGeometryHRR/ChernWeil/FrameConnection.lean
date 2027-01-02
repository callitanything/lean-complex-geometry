module

public import ComplexGeometryHRR.ChernWeil.AmbientConnection
public import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The connection matrix in a frame

A trivialization `e` of a bundle on an open set `U` gives the connection matrix `Γ` of a connection
`∇`, a one-form on `U` whose values are endomorphisms of the model fiber.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti AtiyahSinger Bundle Filter TopologicalSpace
open scoped Bundle Manifold ContDiff Topology

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {M : Type} [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]
  {E : M → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [TopologicalSpace (TotalSpace G E)]
  [FiberBundle G E] [VectorBundle ℂ G E]
  [VectorBundle ℝ G E] [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)]

variable (cov : CovariantDerivative 𝓘(ℝ, F) G E)
  (e : Trivialization G (π G E))
  [MemTrivializationAtlas e]

/-- The domain of a trivialization. -/
def frameDomain : Opens M := ⟨e.baseSet, e.open_baseSet⟩

/-- The inclusion of the domain of a trivialization. -/
def frameInclusion : C^∞⟮𝓘(ℝ, F), frameDomain e;
    𝓘(ℝ, F), M⟯ := ⟨Subtype.val, contMDiff_subtypeVal⟩

/-- The coordinates of the derivative of the section with constant coordinates `u`. -/
def frameDerivative (hc : IsComplexLinear cov) (x : frameDomain e)
    (v : TangentSpace 𝓘(ℝ, F) x) : G →ₗ[ℂ] G where
  toFun u := e.linearMapAt ℂ x.1
    (cov (fun y ↦ e.symm y u) x.1 (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (frameInclusion (F := F) e) x v))
  map_add' u u' := by
    have hs (u : G) := smoothSectionAt_symm (F := F) (G := G) e x.2 u
    have hf : cov (fun y ↦ e.symm y (u + u')) x.1 =
        cov ((fun y ↦ e.symm y u) + fun y ↦ e.symm y u') x.1 := by
      refine cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((hs _).mdifferentiableAt (by simp)) (((hs u).add_section
          (hs u')).mdifferentiableAt (by simp)) Filter.univ_mem ?_
      filter_upwards [e.open_baseSet.mem_nhds x.2] with y hy
      change e.symm y (u + u') = e.symm y u + e.symm y u'
      rw [← e.symmₗ_apply (R := ℂ) hy, ← e.symmₗ_apply (R := ℂ) hy, ← e.symmₗ_apply (R := ℂ) hy,
        map_add]
    rw [hf, cov.isCovariantDerivativeOnUniv.add ((hs u).mdifferentiableAt (by simp))
      ((hs u').mdifferentiableAt (by simp))]
    exact map_add _ _ _
  map_smul' c u := by
    have hs (u : G) := smoothSectionAt_symm (F := F) (G := G) e x.2 u
    have hf : cov (fun y ↦ e.symm y (c • u)) x.1 = cov (fun y ↦ c • e.symm y u) x.1 := by
      refine cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((hs _).mdifferentiableAt (by simp))
          ((smoothSectionAt_smul (hs u) contMDiffAt_const).mdifferentiableAt (by simp))
            Filter.univ_mem ?_
      filter_upwards [e.open_baseSet.mem_nhds x.2] with y hy
      rw [← e.symmₗ_apply (R := ℂ) hy, ← e.symmₗ_apply (R := ℂ) hy, map_smul]
    rw [hf]
    exact (congrArg (e.linearMapAt ℂ x.1) (hc _ x.1 ((hs u).mdifferentiableAt (by simp)) c _)).trans
      (map_smul _ _ _)

/-- The derivative of a section with constant coordinates, in the same coordinates. -/
def frameRough (u : G) : RoughForm 𝓘(ℝ, F) (frameDomain e) G 1 := fun x ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ _ G (0 : Fin 1) (LinearMap.toContinuousLinearMap
    (𝕜 := ℝ) (E := F) (((e.linearMapAt ℂ x.1).restrictScalars ℝ).comp
      ((cov (fun y ↦ e.symm y u) x.1).toLinearMap.comp
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (frameInclusion (F := F) e) x).toLinearMap)))

variable [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

omit [FiniteDimensional ℂ G] in
theorem isSmoothForm_frameRough (u : G) :
    IsSmoothForm 𝓘(ℝ, F) ∞ (frameRough (F := F) (G := G) cov e u) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, F)) x.1).mem_iff.mp
    (e.open_baseSet.mem_nhds x.2)
  let L : SmoothFiberMap (F := F) (G := G) E G :=
    ⟨fun y ↦ ((ρ y : ℝ) : ℂ) • e.linearMapAt ℂ y, fun s y hs ↦
      contMDiffAt_cutoff_frame ρ.contMDiff e hρ hs⟩
  let ψ := SmoothForm.mpullback (frameInclusion (F := F) e) (frameInclusion (F := F) e).contMDiff
    (covariantForm cov L (smoothSectionAt_cutoff ρ.contMDiff e hρ u))
  have hψ : IsSmoothForm 𝓘(ℝ, F) ∞ ψ.val :=
    (isSmoothForm_def ∞ _).mpr ((isSmoothBundleForm_def ∞ _).mp (mem_smoothBundleForms.mp ψ.2))
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply] at hψ
  refine (hψ x v).congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ y : frameDomain e in 𝓝 x, ∀ᶠ z in 𝓝 y.1, ρ z = 1 :=
    continuous_subtypeVal.continuousAt.eventually ρ.eventuallyEq_one.eventually_nhds
  filter_upwards [h1] with y hy
  have hs : cov (fun z ↦ ρ z • e.symm z u) y.1 = cov (fun z ↦ e.symm z u) y.1 := by
    refine cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((smoothSectionAt_cutoff ρ.contMDiff e hρ u y.1).mdifferentiableAt (by simp))
        ((smoothSectionAt_symm e y.2 u).mdifferentiableAt (by simp)) Filter.univ_mem ?_
    filter_upwards [hy] with z hz
    rw [hz, one_smul]
  rw [SmoothForm.mpullback_apply]
  change e.linearMapAt ℂ y.1 (cov (fun z ↦ e.symm z u) y.1 _) =
    ((ρ y.1 : ℝ) : ℂ) • e.linearMapAt ℂ y.1 (cov (fun z ↦ ρ z • e.symm z u) y.1 _)
  rw [hy.self_of_nhds, Complex.ofReal_one, one_smul, hs]
  rfl

/-- The connection matrix in a frame. -/
def frameConnectionForm : SmoothForm 𝓘(ℝ, F) (frameDomain e)
    (End G) 1 :=
  columnForm fun a ↦ ⟨frameRough cov e (Module.finBasis ℂ G a),
    (isSmoothForm_frameRough cov e _).mem_smoothBundleForms⟩

/-- The value of the connection matrix is the derivative in the frame. -/
theorem frameConnectionForm_apply (hc : IsComplexLinear cov)
    (x : frameDomain e) (v : Fin 1 → TangentSpace 𝓘(ℝ, F) x) (u : G) :
    (frameConnectionForm cov e).val x v u = frameDerivative cov e hc x (v 0) u :=
  columnForm_apply _ x v (frameDerivative cov e hc x (v 0)) (fun _ ↦ rfl) u

end IndexInterop.ChernWeil
