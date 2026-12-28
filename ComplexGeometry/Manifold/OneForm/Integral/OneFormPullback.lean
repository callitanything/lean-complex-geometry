module

public import ComplexGeometry.Manifold.OneForm.Integral.RealOneForm

/-!
# Change of variables for real one-forms
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

namespace RealOneForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {α η : RealOneForm E M}
  {u v : M → ℝ}

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N]

/-- The value at a tangent vector is obtained by applying the differential
of the parameterization first. -/
def pullback (α : RealOneForm E M) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ChartedSpace F N] (f : N → M) : RealOneForm F N :=
  fun z ↦ (α (f z)).comp (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f z)

/-- In a vector space identify all the tangent spaces with the model. -/
def coeff (α : RealOneForm E M) (f : F → M) (z : F) : F →L[ℝ] ℝ :=
  (α.pullback F f z).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap

theorem HasPrimitiveAt.pullback {f : N → M} {z : N} (h : α.HasPrimitiveAt u (f z))
    (hf : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f y) :
    (α.pullback F f).HasPrimitiveAt (u ∘ f) z := by
  filter_upwards [hf,hf.self_of_nhds.continuousAt.eventually h.eventually] with y hy hu
  refine ⟨hu.smooth.comp _ hy,?_⟩
  rw [mvfderiv_comp _ (hu.smooth.mdifferentiableAt (by simp)) (hy.mdifferentiableAt (by simp)),
    hu.deriv]
  rfl

theorem LocallyExact.pullback (h : α.LocallyExact) {f : N → M}
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f) : (α.pullback F f).LocallyExact := by
  intro z
  obtain ⟨u,hu⟩ := h (f z)
  exact ⟨u ∘ f,hu.pullback (Eventually.of_forall hf)⟩

theorem HasPrimitiveAt.coeff_eq {f : F → M} {z : F} (h : α.HasPrimitiveAt u (f z))
    (hf : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,E) f z) :
    α.coeff f z = fderiv ℝ (u ∘ f) z := by
  have he := mvfderiv_comp z (h.smooth.mdifferentiableAt (by simp)) hf
  rw [mvfderiv_eq_fderiv,h.deriv] at he
  unfold coeff RealOneForm.pullback
  rw [← he]
  ext v
  rfl

theorem HasPrimitiveAt.coeff_eventuallyEq {f : F → M} {z : F} (h : α.HasPrimitiveAt u (f z))
    (hf : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f w) :
    α.coeff f =ᶠ[𝓝 z] fderiv ℝ (u ∘ f) := by
  filter_upwards [hf,hf.self_of_nhds.continuousAt.eventually h.eventually] with y hy hu
  exact hu.coeff_eq (hy.mdifferentiableAt (by simp))

theorem coeff_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (α : RealOneForm E M) {f : N → M} {g : G → N}
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f) (hg : ContMDiff 𝓘(ℝ,G) 𝓘(ℝ,F) ∞ g) :
    α.coeff (f ∘ g) = (α.pullback F f).coeff g := by
  funext x
  unfold coeff RealOneForm.pullback
  rw [mfderiv_comp x ((hf _).mdifferentiableAt (by simp)) ((hg x).mdifferentiableAt (by simp))]
  rfl

theorem Exact.pullback (h : α.Exact) {f : N → M}
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f) : (α.pullback F f).Exact := by
  obtain ⟨u,hu,rfl⟩ := h
  refine ⟨u ∘ f,hu.comp hf,?_⟩
  funext x
  exact mvfderiv_comp x ((hu _).mdifferentiableAt (by simp)) ((hf x).mdifferentiableAt (by simp))

end RealOneForm

end ComplexGeometry
