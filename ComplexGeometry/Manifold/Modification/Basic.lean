module

public import ComplexGeometry.Manifold.Canonical.Ring.RingPullback
import ComplexGeometry.Manifold.Canonical.Section.PowerDescent
import ComplexGeometry.Manifold.Canonical.Section.PowerHartogs

/-!
# Canonical ring of a modification

Suppose a holomorphic map has a holomorphic inverse branch outside a
codimension-two set and that this branch has dense image. Pullback is an
isomorphism on the canonical ring. The proof uses Hartogs extension on the
target and allows an exceptional divisor in the source.
-/

public noncomputable section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.HasCodimTwoCharts

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
  {φ : M → N} {σ : N → M} {S : Set N}
  (h : HasCodimTwoCharts E S) (hS : IsClosed S)
  (hφ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)
  (hσ : IsLocalDiffeomorphOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ σ Sᶜ)
  (hi : ∀ y ∈ Sᶜ, φ (σ y) = y)
  (hd : Dense (σ '' Sᶜ))

include hi in
private theorem transfer_leftInverse (n : ℕ) :
    LeftInverse (h.transfer hS hσ (n : ℤ)) (pluricanonicalPullback hφ n) := by
  intro f
  apply canonicalPower_ext_of_dense h.dense_compl
  intro y hy
  rw [h.transfer_apply_off hS hσ (n : ℤ) (pluricanonicalPullback hφ n f) hy]
  change mapJacobian E σ y (σ y) y ^ (n : ℤ) *
    (mapJacobian E φ (σ y) (φ (σ y)) (σ y) ^ (n : ℤ) * f.val (φ (σ y))) = f.val y
  have hloc : φ ∘ σ =ᶠ[𝓝 y] id :=
    Filter.eventuallyEq_of_mem (hS.isOpen_compl.mem_nhds hy) (fun z hz ↦ hi z hz)
  have hj := mapJacobian_comp (hσ ⟨y, hy⟩).contMDiffAt hφ.contMDiffAt
  have hone := mapJacobian_local_id (E := E) hloc
  rw [hi y hy] at hj
  rw [hj] at hone
  rw [hi y hy, ← mul_assoc, ← mul_zpow,
    mul_comm (mapJacobian E σ y (σ y) y), hone, one_zpow, one_mul]

include hi hd in
private theorem transfer_rightInverse (n : ℕ) :
    RightInverse (h.transfer hS hσ (n : ℤ)) (pluricanonicalPullback hφ n) := by
  intro f
  apply (h.transfer_injective hS hσ (n : ℤ) hd)
  exact h.transfer_leftInverse hS hφ hσ hi n (h.transfer hS hσ (n : ℤ) f)

include h hS hσ hi hd in
theorem pluricanonicalPullback_bijective (n : ℕ) :
    Bijective (pluricanonicalPullback hφ n) := by
  exact ⟨(h.transfer_leftInverse hS hφ hσ hi n).injective,
    (h.transfer_rightInverse hS hφ hσ hi hd n).surjective⟩

include h hS hσ hi hd in
theorem canonicalRingPullback_bijective :
    Bijective (canonicalRingPullback hφ) := by
  constructor
  · intro p q hpq
    apply Subtype.ext
    ext n x
    have he := congrArg (fun u : canonicalRing E M ↦ u.val.coeff n) hpq
    simp only [coeff_canonicalRingPullback] at he
    have hdeg := (h.pluricanonicalPullback_bijective hS hφ hσ hi hd n).injective
      (a₁ := ⟨_, p.property n⟩) (a₂ := ⟨_, q.property n⟩) (Subtype.ext he)
    exact congrFun (congrArg Subtype.val hdeg) x
  · intro p
    refine ⟨∑ n ∈ p.val.support, canonicalTerm n
      (h.transfer hS hσ (n : ℤ) ⟨p.val.coeff n, p.property n⟩), ?_⟩
    rw [map_sum]
    conv_rhs => rw [canonicalRing_sum p]
    apply Finset.sum_congr rfl
    intro n hn
    rw [canonicalRingPullback_term]
    congr 1
    exact h.transfer_rightInverse hS hφ hσ hi hd n _

include h hS hφ hσ hi hd in
theorem plurigenus_eq (n : ℕ) :
    plurigenus E M n = plurigenus E N n := by
  let e := LinearEquiv.ofBijective (pluricanonicalPullback hφ n)
    (h.pluricanonicalPullback_bijective hS hφ hσ hi hd n)
  exact e.finrank_eq.symm

include h hS hφ hσ hi hd in
theorem kodairaDimension_eq :
    kodairaDimension E M = kodairaDimension E N := by
  let e := AlgEquiv.ofBijective (canonicalRingPullback hφ)
    (h.canonicalRingPullback_bijective hS hφ hσ hi hd)
  apply le_antisymm
  · exact kodairaDimension_le_of_injective E M e.symm.toAlgHom e.symm.injective
  · exact kodairaDimension_le_of_injective E N e.toAlgHom e.injective

end ComplexGeometry.HasCodimTwoCharts
