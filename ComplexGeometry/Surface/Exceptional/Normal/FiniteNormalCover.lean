module

public import ComplexGeometry.Surface.Exceptional.Normal.NormalFrameAnalytic
public import ComplexGeometry.Surface.Exceptional.Normal.NormalFrameBounds
public import ComplexGeometry.Analysis.Cousin.AffinePartition

/-!
# A finite cover of the rational curve by controlled surface charts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace ExceptionalNeighbourhood

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {i : RiemannSphere → X} {a x : RiemannSphere} {z : ℂ}
variable [FiniteDimensional ℂ E] {P : NormalProjection E i (hyperplane.power (-1))}

open ProjectiveGrowth

structure Atlas (P : NormalProjection E i (hyperplane.power (-1))) where
  centres : Finset RiemannSphere
  frame : ∀ a : ↥centres, Frame P a.val
  patch : ↥centres → Set RiemannSphere
  isOpen : ∀ a, IsOpen (patch a)
  cover : ∀ x, ∃ a, x ∈ patch a
  regular : ∀ a, ∀ x ∈ closure (patch a), (frame a).Good x
  bound : ℝ
  pos : 1 ≤ bound
  controls : ∀ a, ∀ x ∈ closure (patch a), (frame a).size x ≤ bound

theorem exists_atlas (e : E ≃L[ℂ] ℂ × ℂ) (C : IsEmbeddedRationalCurve E i)
    (P : NormalProjection E i (hyperplane.power (-1))) : Nonempty (Atlas P) := by
  classical
  let F (a : RiemannSphere) := (exists_frame P e C a).some
  choose U ho hm hU using fun a ↦ (F a).exists_patch e C
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ ↦ mem_iUnion.mpr ⟨x,hm x⟩)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun a : ↥s ↦ (F a).size a + 1)
  refine ⟨⟨s,fun a ↦ F a,fun a ↦ U a,fun a ↦ ho a,?_,fun a x hx ↦
    (hU a x hx).1,max 1 B,le_max_left _ _,?_⟩⟩
  · intro x
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨h,hx⟩ := mem_iUnion.mp ha
    exact ⟨⟨a,h⟩,hx⟩
  · intro a x hx
    exact (hU a x hx).2.trans ((hB (mem_range_self a)).trans (le_max_right _ _))

namespace Atlas

variable (T : Atlas P)

theorem good {a : ↥T.centres} (hx : x ∈ T.patch a) : (T.frame a).Good x :=
  T.regular a x (subset_closure hx)

theorem size_le {a : ↥T.centres} (hx : x ∈ T.patch a) : (T.frame a).size x ≤ T.bound :=
  T.controls a x (subset_closure hx)

theorem outer_eq {a : ↥T.centres} (hx : (↑z : RiemannSphere) ∈ T.patch a)
    (hz : T.bound < ‖z‖) : a.val = infinity := by
  have hb : weight (chartAt ℂ a.val (↑z : RiemannSphere)) ≤ T.bound :=
    (le_max_left _ _).trans (T.size_le hx)
  generalize a.val = b at hb ⊢
  induction b using OnePoint.rec with
  | infty => rfl
  | coe w =>
    rw [chartAt_coe,affine_coe] at hb
    exact (hz.not_ge ((norm_le_weight z).trans hb)).elim

def affineCover : Cover ↥T.centres where
  U a := OnePoint.some ⁻¹' T.patch a
  isOpen a := (T.isOpen a).preimage OnePoint.continuous_coe
  cover z := T.cover ↑z
  radius := T.bound
  one_le := T.pos
  outer := by
    intro a b z ha hb hz
    exact Subtype.ext ((T.outer_eq ha hz).trans (T.outer_eq hb hz).symm)

end Atlas

end ExceptionalNeighbourhood

end ComplexGeometry
