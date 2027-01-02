module

public import ComplexGeometry.Surface.Inoue.FiberwiseInoue
import ComplexGeometry.Fibration.RegularFiber.RegularFiberOpen
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
import ComplexGeometry.Surface.Inoue.Map.Equivalence

/-!
# Fiberwise Inoue coordinates and restriction to an open set of the base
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

abbrev submersionFiberAtlas (b : B) : EmbeddedAtlas F E (π ⁻¹' {b}) :=
  regularFiberAtlas e hp b (fun x _ ↦ hd x)

def HasInoueFibers : Prop :=
  ∀ b, letI := (submersionFiberAtlas e hp hd b).chartedSpace
       IsInoueSurface F (π ⁻¹' {b})

variable {e hp hd} {U : Opens B}

theorem HasInoueFibers.isConnected (h : HasInoueFibers e hp hd) (b : B) :
    IsConnected (π ⁻¹' {b}) := by
  let := (submersionFiberAtlas e hp hd b).chartedSpace
  exact isConnected_iff_connectedSpace.mpr (h b).surface.connected

theorem HasInoueFibers.surjective (h : HasInoueFibers e hp hd) : Surjective π := by
  intro b
  exact (h.isConnected b).nonempty

theorem HasInoueFibers.tube (h : HasInoueFibers e hp hd) (U : Opens B) :
    HasInoueFibers e (contMDiff_tubeProjection hp U)
      (fun y ↦ surjective_mfderiv_tubeProjection hp y (hd y.val)) := by
  intro c
  let := (submersionFiberAtlas e hp hd c.val).chartedSpace
  let := (tubeFiberAtlas e hp c (fun y _ ↦ hd y)).chartedSpace
  let := (tubeFiberAtlas e hp c (fun y _ ↦ hd y)).isManifold
  have hh := (h c.val).of_diffeomorph (regularFiberOpenEquiv e hp c (fun y _ ↦ hd y))
  exact hh

theorem HasInoueBranchAt.of_tube {x : fiberTube hp.continuous U}
    (h : HasInoueBranchAt (submersionFiberAtlas e (contMDiff_tubeProjection hp U)
      (fun y ↦ surjective_mfderiv_tubeProjection hp y (hd y.val))) x) :
    HasInoueBranchAt (submersionFiberAtlas e hp hd) x.val := by
  obtain ⟨w,hw⟩ := h
  let W : M → ℂ := extend (Subtype.val : fiberTube hp.continuous U → M) w 0
  have he : (fun z : fiberTube hp.continuous U ↦ W z.val) = w :=
    funext fun z ↦ Subtype.val_injective.extend_apply w _ z
  refine ⟨W,?_⟩
  rw [← (fiberTube hp.continuous U).isOpen.isOpenMap_subtypeVal.map_nhds_eq
    (continuous_subtypeVal.continuousAt (x := x)),eventually_map]
  filter_upwards [hw] with y hy
  refine ⟨?_,?_⟩
  · rw [← contMDiffAt_subtype_iff (x := y),he]
    exact hy.1
  let c := tubeProjection hp.continuous U y
  let i := regularFiberOpenEquiv e hp c (fun z _ ↦ hd z)
  let := (submersionFiberAtlas e hp hd c.val).chartedSpace
  let := (tubeFiberAtlas e hp c (fun z _ ↦ hd z)).chartedSpace
  let z : ↥(π ⁻¹' {c.val}) := ⟨y.val,rfl⟩
  have hg : IsInoueGerm F (w ∘ Subtype.val) (i z) := hy.2
  have h' := hg.comp i
  have hh : (w ∘ Subtype.val) ∘ i = W ∘ Subtype.val := by
    funext v
    exact (congrFun he (i v).val).symm
  rw [hh] at h'
  exact h'

end ComplexGeometry
