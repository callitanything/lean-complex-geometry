module

public import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormPeriod
public import ComplexGeometry.Topology.Period.Cocycle.Covering
import ComplexGeometry.Topology.Period.Cocycle.PeriodPrimitive
public import ComplexGeometry.Manifold.OneForm.Cohomology.ClosedOneForm
import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormConstants
import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormPoincare

/-!
# The period of a closed one-form and the obstruction to exactness

Differences of local primitives define a locally constant additive
cocycle. On its associated covering the form has a single primitive.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

namespace RealOneForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {α η : RealOneForm E M}
  {u v : M → ℝ}

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem LocallyExact.exists_cocycle (h : α.LocallyExact) :
    ∃ (D : PeriodCocycle M ℝ) (b : M → ℝ), α.PrimitiveAlong D.proj (D.potential b) := by
  choose f hf using h
  choose U hu ho hm using fun i ↦ mem_nhds_iff.mp (hf i).eventually
  let D : PeriodCocycle M ℝ :=
    { domain := U
      isOpen := ho
      mem := hm
      delta := fun i j x ↦ f i x - f j x
      locally_constant := fun i j _ hi hj ↦ (hu i hi).sub_eventually_eq (hu j hj)
      add := fun i j k x _ _ _ ↦ sub_add_sub_cancel _ _ _ }
  let b := fun x ↦ f x x
  refine ⟨D,b,?_⟩
  intro z
  let i := D.proj z
  let r := (D.flat.coord i z).value
  refine ⟨_,(hf i).const_add r,?_⟩
  filter_upwards [D.flat.coord_eventually z (i := i) (D.mem i),
    D.quotient.continuous.continuousAt.preimage_mem_nhds ((D.isOpen i).mem_nhds (D.mem i))]
    with y hy hi
  rw [D.potential_eq b y hi,hy]
  change r + (f i (D.proj y) - f (D.proj y) (D.proj y)) + f (D.proj y) (D.proj y) = _
  rw [add_assoc,sub_add_cancel]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem Exact.isPeriod_zero (h : α.Exact) : α.IsPeriod 0 := by
  obtain ⟨u,hu,rfl⟩ := h
  intro x γ
  refine ⟨u ∘ γ,fun z ↦ ⟨u,Eventually.of_forall (fun y ↦ ⟨hu y,rfl⟩),
    Eventually.of_forall fun _ ↦ rfl⟩,?_⟩
  simp [γ.target,γ.source]

variable [PathConnectedSpace M]

theorem LocallyExact.existsUnique_period (h : α.LocallyExact) :
    ∃! L, α.IsPeriod L := by
  obtain ⟨D,b,hD⟩ := h.exists_cocycle
  obtain ⟨L,hL,_⟩ := D.exists_period b
  have he := IsPeriod.of_cover D.quotient.surjective hD hL
  exact ⟨L,he,fun _ h' ↦ h'.unique he⟩

theorem Closed.existsUnique_period (h : α.Closed) : ∃! L, α.IsPeriod L :=
  h.locallyExact.existsUnique_period

theorem exact_iff_isPeriod_zero : α.Exact ↔ α.IsPeriod 0 := by
  refine ⟨Exact.isPeriod_zero,fun h ↦ ?_⟩
  let := ChartedSpace.locallyPathConnectedSpace E M
  obtain ⟨D,b,hD⟩ := h.locallyExact.exists_cocycle
  obtain ⟨L,hL,_⟩ := D.exists_period b
  have he := IsPeriod.of_cover D.quotient.surjective hD hL
  have hz := he.unique h
  obtain ⟨f,hf⟩ := IsCoverPeriod.exists_primitive D.quotient hL
    (fun g ↦ ⟨_,D.potential_smul b g⟩) isOpen_univ isPathConnected_univ
    (fun _ _ _ ↦ by rw [hz,AddMonoidHom.zero_apply])
  have hp (x : M) : α.HasPrimitiveAt f x := by
    obtain ⟨z,rfl⟩ := D.quotient.surjective x
    obtain ⟨u,hu,hu'⟩ := hD z
    obtain ⟨r,hr⟩ := hf z (mem_univ _)
    apply (hu.const_add (-r)).congr
    rw [← D.quotient.isCoveringMap.isLocalHomeomorph.map_nhds_eq z]
    apply eventually_map.mpr
    filter_upwards [hu'.and hr] with y hy
    rw [← hy.1,hy.2,neg_add_cancel_left]
  exact ⟨f,fun x ↦ (hp x).smooth,funext fun x ↦ (hp x).deriv⟩

end RealOneForm

end ComplexGeometry
