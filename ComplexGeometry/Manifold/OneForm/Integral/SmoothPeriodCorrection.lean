module

public import ComplexGeometry.Topology.Covering.Deck.CoverBranches
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth local primitives from a character potential

No continuity is assumed of the original potential. Subtracting the
weighted average of its values on local lifts makes its restrictions
smooth, while preserving all differences on a fiber of the covering.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem exists_smooth_correction [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {ι : Type*} {s : ι → Set M} (ho : ∀ i, IsOpen (s i)) (hc : ∀ x, ∃ i, x ∈ s i)
    (v : ι → M → ℝ)
    (hv : ∀ i j x, x ∈ s i → x ∈ s j →
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ (v i - v j) x) :
    ∃ b : M → ℝ, ∀ i x, x ∈ s i → ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ (v i - b) x := by
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E)
    isClosed_univ s ho (fun x _ ↦ mem_iUnion.mpr (hc x))
  let b : M → ℝ := fun x ↦ ∑ᶠ j, ρ j x • v j x
  refine ⟨b,fun i x hx ↦ ?_⟩
  let g := fun j ↦ v i - v j
  have he : v i - b = fun y ↦ ∑ᶠ j, ρ j y • g j y := by
    funext y
    rw [Pi.sub_apply,← ρ.sum_finsupport_smul_eq_finsum y g]
    unfold b
    rw [← ρ.sum_finsupport_smul_eq_finsum y v]
    simp only [g,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,
      ρ.sum_finsupport y (mem_univ _),one_smul]
  rw [he]
  exact ρ.contMDiffAt_finsum (n := ⊤) (g := g) fun j hj ↦ hv i j x hx (hρ j hj)

namespace CoverBranches

variable {T G : Type*} [TopologicalSpace T] [Group G] [MulAction G T]
  {p : T → M} (D : CoverBranches p G) {v : T → ℝ}
  (hv : ∀ g : G, ∃ r : ℝ, ∀ t, v (g • t) = r + v t)

include hv

theorem exists_local_shift {i j x : M} (hi : x ∈ D.domain i) (hj : x ∈ D.domain j) :
    ∃ r : ℝ, ∀ᶠ y in 𝓝 x, v (D.lift j y) = r + v (D.lift i y) := by
  obtain ⟨r,hr⟩ := hv (D.change i j x)
  refine ⟨r,?_⟩
  filter_upwards [(D.domain i).isOpen.eventually_mem hi,(D.domain j).isOpen.eventually_mem hj,
    D.eventually_change hi hj] with y hy hz he
  rw [← D.change_smul hy hz,he,hr]

theorem exists_smooth_correction [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    [IsManifold 𝓘(ℝ,E) ∞ M] :
    ∃ b : M → ℝ, ∀ i x, x ∈ D.domain i →
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ ((v ∘ D.lift i) - b) x := by
  apply ComplexGeometry.exists_smooth_correction (s := fun i ↦ D.domain i)
    (fun i ↦ (D.domain i).isOpen) (fun x ↦ ⟨x,D.mem x⟩) (fun i ↦ v ∘ D.lift i)
  intro i j x hi hj
  obtain ⟨r,hr⟩ := D.exists_local_shift hv hj hi
  apply (contMDiffAt_const (c := r)).congr_of_eventuallyEq
  filter_upwards [hr] with y hy
  exact sub_eq_iff_eq_add.mpr hy

end CoverBranches

end ComplexGeometry
