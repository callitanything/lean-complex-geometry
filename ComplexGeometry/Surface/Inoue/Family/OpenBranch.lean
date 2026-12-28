module

public import ComplexGeometry.Surface.Inoue.FibrewiseInoue
public import ComplexGeometry.Fibration.RegularFibre.RegularFibreOpen

/-!
# Fibrewise Inoue coordinates and restriction to an open set of the base
-/

@[expose] public noncomputable section

open Function Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

variable {E F D M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace D B]
  [FiniteDimensional ℂ F] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,D) ∞ B] {π : M → B}
  (e : E ≃ₗ[ℂ] F × D) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ π)
  (hpr : IsProperMap π) (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) π x))

abbrev submersionFibreAtlas (b : B) : EmbeddedAtlas F E (π ⁻¹' {b}) :=
  regularFibreAtlas e hp b (fun x _ ↦ hd x)

def HasInoueFibres : Prop :=
  ∀ b, letI := (submersionFibreAtlas e hp hd b).chartedSpace
       IsInoueSurface F (π ⁻¹' {b})

variable {e hp hd} {U : Opens B}

theorem HasInoueFibres.isConnected (h : HasInoueFibres e hp hd) (b : B) :
    IsConnected (π ⁻¹' {b}) := by
  let := (submersionFibreAtlas e hp hd b).chartedSpace
  exact isConnected_iff_connectedSpace.mpr (h b).surface.connected

theorem HasInoueFibres.surjective (h : HasInoueFibres e hp hd) : Surjective π := by
  intro b
  exact (h.isConnected b).nonempty

theorem HasInoueFibres.tube (h : HasInoueFibres e hp hd) (U : Opens B) :
    HasInoueFibres e (contMDiff_tubeProjection hp U)
      (fun y ↦ surjective_mfderiv_tubeProjection hp y (hd y.val)) := by
  intro c
  let := (submersionFibreAtlas e hp hd c.val).chartedSpace
  let := (tubeFibreAtlas e hp c (fun y _ ↦ hd y)).chartedSpace
  let := (tubeFibreAtlas e hp c (fun y _ ↦ hd y)).isManifold
  have hh := (h c.val).of_diffeomorph (regularFibreOpenEquiv e hp c (fun y _ ↦ hd y))
  exact hh

theorem HasInoueBranchAt.of_tube {x : fibreTube hp.continuous U}
    (h : HasInoueBranchAt (submersionFibreAtlas e (contMDiff_tubeProjection hp U)
      (fun y ↦ surjective_mfderiv_tubeProjection hp y (hd y.val))) x) :
    HasInoueBranchAt (submersionFibreAtlas e hp hd) x.val := by
  obtain ⟨w,hw⟩ := h
  let W : M → ℂ := extend (Subtype.val : fibreTube hp.continuous U → M) w 0
  have he : (fun z : fibreTube hp.continuous U ↦ W z.val) = w :=
    funext fun z ↦ Subtype.val_injective.extend_apply w _ z
  refine ⟨W,?_⟩
  rw [← (fibreTube hp.continuous U).isOpen.isOpenMap_subtypeVal.map_nhds_eq
    (continuous_subtypeVal.continuousAt (x := x)),eventually_map]
  filter_upwards [hw] with y hy
  refine ⟨?_,?_⟩
  · rw [← contMDiffAt_subtype_iff (x := y),he]
    exact hy.1
  let c := tubeProjection hp.continuous U y
  let i := regularFibreOpenEquiv e hp c (fun z _ ↦ hd z)
  let := (submersionFibreAtlas e hp hd c.val).chartedSpace
  let := (tubeFibreAtlas e hp c (fun z _ ↦ hd z)).chartedSpace
  let z : ↥(π ⁻¹' {c.val}) := ⟨y.val,rfl⟩
  have hg : IsInoueGerm F (w ∘ Subtype.val) (i z) := hy.2
  have h' := hg.comp i
  have hh : (w ∘ Subtype.val) ∘ i = W ∘ Subtype.val := by
    funext v
    exact (congrFun he (i v).val).symm
  rw [hh] at h'
  exact h'

end ComplexGeometry
