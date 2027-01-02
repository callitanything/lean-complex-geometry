module

import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductCohomology
public import Mathlib.Topology.Connected.LocallyPathConnected
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# Transporting cohomology from one fiber of a continuous marking
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

open RationalCohomology

variable {X B F Z : Type} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace F] [TopologicalSpace Z] [LocallyPathConnectedSpace Z]
  {p : C(X,B)} {u : Z → B} (hu : Continuous u)
  (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z})) (he : Continuous fun a : Z × F ↦ (e a.1 a.2).val)
  {U : Opens B} {t : Z} (ht : u t ∈ U)

include hu he ht in
theorem eventually_pullback_marked_tube (n : ℕ) :
    ∀ᶠ s in 𝓝 t, ∀ hs : u s ∈ U,
      pullback ((inclusionInTube p (U := U) ⟨u t,ht⟩).comp (e t).toContinuousMap) n =
      pullback ((inclusionInTube p (U := U) ⟨u s,hs⟩).comp (e s).toContinuousMap) n := by
  filter_upwards [pathComponentIn_mem_nhds (hu.continuousAt (U.isOpen.mem_nhds ht))]
    with s hj
  intro hs
  obtain ⟨γ,hγ⟩ := (show JoinedIn (u ⁻¹' (U : Set B)) t s from hj)
  apply pullback_eq_of_homotopic
  let H : C(unitInterval × F, ↥(p ⁻¹' (U : Set B))) :=
    ⟨fun a ↦ ⟨(e (γ a.1) a.2).val, show p _ ∈ U from
      (show p (e (γ a.1) a.2).val = u (γ a.1) from (e _ _).property).symm ▸
        (show u (γ a.1) ∈ U from hγ a.1)⟩,
     (he.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
  refine ⟨⟨H, ?_, ?_⟩⟩
  · intro x
    apply Subtype.ext
    change (e (γ 0) x).val = (e t x).val
    rw [γ.source]
  · intro x
    apply Subtype.ext
    change (e (γ 1) x).val = (e s x).val
    rw [γ.target]

include hu he ht in
theorem exists_marked_tube_class {Y : Type} [TopologicalSpace Y]
    [ContractibleSpace ↥U] (w : FiberProductChart p (U : Set B) Y)
    {n : ℕ} (x : RationalCohomology F n) :
    ∃ a : RationalCohomology ↥(p ⁻¹' (U : Set B)) n, ∀ᶠ s in 𝓝 t, ∀ hs : u s ∈ U,
      pullback (inclusionInTube p (U := U) ⟨u s,hs⟩) n a =
        pullback (e s).symm.toContinuousMap n x := by
  obtain ⟨a,ha⟩ := (w.bijective_pullback_inclusionInTube ⟨u t,ht⟩ n).surjective
    ((homeomorphPullback (e t) n).symm x)
  refine ⟨a, ?_⟩
  filter_upwards [eventually_pullback_marked_tube hu e he ht n] with s hs
  intro h
  apply (homeomorphPullback (e s) n).injective
  rw [← homeomorphPullback_symm_apply, LinearEquiv.apply_symm_apply,
    homeomorphPullback_apply, pullback_comp_apply, ← hs h, ← pullback_comp_apply, ha]
  exact (homeomorphPullback (e t) n).apply_symm_apply x

end ComplexGeometry
