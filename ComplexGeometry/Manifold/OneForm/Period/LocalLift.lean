module

public import ComplexGeometry.Manifold.OneForm.Period.LatticePrimitives

/-!
# Changing local lifts of the period map
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LatticePrimitives

open Module

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {L : Submodule ℤ (J → ℂ)}
  (D : LatticePrimitives E X L)
  [Fintype J] [DiscreteTopology L]
  {v : X → J → ℂ} {x : X} (hv : ContinuousAt v x)
  (he : ∀ᶠ y in 𝓝 x, translationProjection L (v y) = D.periodMap y)

include hv he

theorem eventually_eq_add_lift {i : X} (hi : x ∈ D.domain i) :
    ∀ᶠ y in 𝓝 x, v y = v x - D.lift i x + D.lift i y := by
  have hn : ∀ᶠ y in 𝓝 x, v y - D.lift i y ∈ L := by
    filter_upwards [he,(D.domain i).isOpen.mem_nhds hi] with y hy hyi
    exact (translationProjection_eq_iff L).mp (hy.trans (D.periodMap_eq hyi))
  have hdis : IsDiscrete (L : Set (J → ℂ)) := DiscreteTopology.isDiscrete
  obtain ⟨W,hW,hWW⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hdis _ hn.self_of_nhds
  have hw : v x - D.lift i x ∈ W :=
    (show v x - D.lift i x ∈ W ∩ L by rw [hWW]; exact rfl).1
  filter_upwards [hn,(hv.sub (D.continuousAt_lift hi)).preimage_mem_nhds (hW.mem_nhds hw)]
    with y hy hy'
  exact sub_eq_iff_eq_add.mp (hWW.subset ⟨hy',hy⟩)

theorem contMDiffAt_coord (j : J) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ v y j) x := by
  apply (contMDiffAt_const (c := (v x - D.lift x x) j) |>.add
    (D.holomorphic x j x (D.center x))).congr_of_eventuallyEq
  filter_upwards [D.eventually_eq_add_lift hv he (D.center x)] with y hy
  exact congrFun hy j

theorem differential_coord (j : J) :
    (D.forms j).val x = mvfderiv 𝓘(ℂ,E) (fun y ↦ v y j) x := by
  let u := fun y ↦ v y j
  let w := fun y ↦ D.lift x y j
  have hc : (u - w) =ᶠ[𝓝 x] fun _ ↦ u x - w x := by
    filter_upwards [D.eventually_eq_add_lift hv he (D.center x)] with y hy
    exact sub_eq_iff_eq_add.mpr (congrFun hy j)
  have hd : mvfderiv 𝓘(ℂ,E) (u - w) x = mvfderiv 𝓘(ℂ,E) (fun _ ↦ u x - w x) x :=
    hc.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))
  rw [mvfderiv_sub ((D.contMDiffAt_coord hv he j).mdifferentiableAt (by simp))
    ((D.holomorphic x j x (D.center x)).mdifferentiableAt (by simp)),mvfderiv_const] at hd
  exact (D.differential x j x (D.center x)).trans (sub_eq_zero.mp hd).symm

end ComplexGeometry.LatticePrimitives
