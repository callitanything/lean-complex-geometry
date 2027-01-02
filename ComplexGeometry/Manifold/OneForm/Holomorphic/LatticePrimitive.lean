module

import ComplexGeometry.Manifold.OneForm.Holomorphic.Differential
public import Mathlib.Algebra.Module.ZLattice.Basic
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Differentials of holomorphic functions with lattice differences
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {J : Type*} {L : Submodule ℤ (J → ℂ)} [DiscreteTopology L]
  {U : X → Opens X} {g : X → X → J → ℂ}
  (hU : ∀ i, i ∈ U i)
  (hg : ∀ i j x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ g i y j) x)
  (hl : ∀ i k x, x ∈ U i → x ∈ U k → g k x - g i x ∈ L)

include hg hl

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem eventually_eq_lattice_difference {i k x : X} (hi : x ∈ U i) (hk : x ∈ U k) :
    ∀ᶠ y in 𝓝 x, g k y - g i y = g k x - g i x := by
  have hd : IsDiscrete (L : Set (J → ℂ)) := DiscreteTopology.isDiscrete
  obtain ⟨V,hV,he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd _ (hl i k x hi hk)
  have hv : g k x - g i x ∈ V :=
    (show g k x - g i x ∈ V ∩ L by rw [he]; exact rfl).1
  have hc (r) (hr : x ∈ U r) : ContinuousAt (g r) x :=
    continuousAt_pi.mpr fun j ↦ (hg r j x hr).continuousAt
  filter_upwards [(U i).isOpen.eventually_mem hi,(U k).isOpen.eventually_mem hk,
    ((hc k hk).sub (hc i hi)).preimage_mem_nhds (hV.mem_nhds hv)] with y hy hy' hyV
  exact show g k y - g i y ∈ ({g k x - g i x} : Set (J → ℂ)) from
    he ▸ (show g k y - g i y ∈ V ∩ L from ⟨hyV,hl i k y hy hy'⟩)

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem mvfderiv_eq_of_lattice_difference (j : J) {i k x : X} (hi : x ∈ U i) (hk : x ∈ U k) :
    mvfderiv 𝓘(ℂ,E) (fun y ↦ g k y j) x = mvfderiv 𝓘(ℂ,E) (fun y ↦ g i y j) x := by
  let u : X → ℂ := fun y ↦ g k y j
  let v : X → ℂ := fun y ↦ g i y j
  have he : (u - v) =ᶠ[𝓝 x] fun _ ↦ u x - v x :=
    (eventually_eq_lattice_difference hg hl hi hk).mono fun _ h ↦ congrFun h j
  have hd : mvfderiv 𝓘(ℂ,E) (u - v) x = mvfderiv 𝓘(ℂ,E) (fun _ ↦ u x - v x) x :=
    he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))
  rw [mvfderiv_sub (hg k j x hk |>.mdifferentiableAt (by simp))
    (hg i j x hi |>.mdifferentiableAt (by simp)), mvfderiv_const] at hd
  exact sub_eq_zero.mp hd

include hU in
theorem exists_differential_of_lattice_lifts :
    ∃ α : J → holomorphicOneForms E X, ∀ i j x, x ∈ U i →
      (α j).val x = mvfderiv 𝓘(ℂ,E) (fun y ↦ g i y j) x := by
  let a := fun (j : J) (x : X) ↦ mvfderiv 𝓘(ℂ,E) (fun y ↦ g x y j) x
  have he (i : X) (j : J) (x : X) (h : x ∈ U i) : a j x =
      mvfderiv 𝓘(ℂ,E) (fun y ↦ g i y j) x :=
    mvfderiv_eq_of_lattice_difference hg hl j h (hU x)
  have ha (j : J) : a j ∈ holomorphicOneForms E X := by
    refine holomorphicOneForms.of_local_primitive fun x ↦ ⟨_,hg x j x (hU x),?_⟩
    filter_upwards [(U x).isOpen.eventually_mem (hU x)] with y hy using he x j y hy
  exact ⟨fun j ↦ ⟨a j,ha j⟩,he⟩

end ComplexGeometry
