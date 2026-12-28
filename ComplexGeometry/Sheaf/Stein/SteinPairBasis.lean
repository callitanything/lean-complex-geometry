module

public import ComplexGeometry.Sheaf.Stein.SteinPair
public import ComplexGeometry.Sheaf.Stein.CousinPair
public import ComplexGeometry.LineBundle.Cohomology.AcyclicPullback

/-!
# Higher direct images from a scalar Cousin problem along each fibre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Oka Oka.Grauert

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]

/-- Every neighbourhood contains a pair of Stein opens with scalar
Cousin splitting after shrinking, still covering the prescribed subset. -/
def HasSteinPairBasis (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] (S : Set M) : Prop :=
  ∀ W : Opens M, S ⊆ W → ∃ U V P Q : Opens M,
    U ⊔ V ≤ W ∧ SecondCountableTopology U ∧ SecondCountableTopology V ∧
    SteinOpen (holomorphicFunctions E M) U ∧ SteinOpen (holomorphicFunctions E M) V ∧
    S ⊆ ↑(P ⊔ Q : Opens M) ∧ P ≤ U ∧ Q ≤ V ∧ HasCousinSplitting E U V P Q

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]
  {p : M → N} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {ι : Type*} (L : LineCocycle F N ι)

theorem HasSteinPairBasis.pullback {z : N} (hb : HasSteinPairBasis E (p ⁻¹' {z}))
    {W : Opens M} (hw : p ⁻¹' {z} ⊆ W) :
    HasAcyclicPair (L.pullback hp).moduleSheaf (p ⁻¹' {z}) W := by
  let k := L.indexAt z
  have ht : p ⁻¹' {z} ⊆ ((L.pullback hp).domain k : Set M) := by
    intro x hx
    change p x ∈ L.domain k
    rw [show p x = z from hx]
    exact L.mem_domain _
  obtain ⟨U,V,P,Q,h,cU,cV,hu,hv,hS,i,j,hs⟩ :=
    hb (W ⊓ (L.pullback hp).domain k) (fun _ hx ↦ ⟨hw hx,ht hx⟩)
  have hd := h.trans inf_le_right
  exact (L.pullback hp).isCoherent.hasAcyclicPair_of_stein hu hv (h.trans inf_le_left)
    hS i j ((L.pullback hp).splitsOnSmallerPair (le_sup_left.trans hd) (le_sup_right.trans hd)
      i j hs)

theorem LineCocycle.isZero_higherDirectImage_pullback (hc : IsClosedMap p)
    (h : ∀ z : N, (∃ x : M, p ⁻¹' {z} = {x}) ∨ HasSteinPairBasis E (p ⁻¹' {z}))
    (n : ℕ) : IsZero (higherDirectImage hp (L.pullback hp).moduleSheaf (n+1)) := by
  refine isZero_higherDirectImage_of_acyclicPair hp hc ?_ n
  intro z W hw
  rcases h z with ⟨x,hx⟩|hb
  · rw [hx] at hw ⊢
    exact (L.pullback hp).isCoherent.hasAcyclicPair_of_singleton (singleton_subset_iff.mp hw)
  · exact hb.pullback hp L hw

end ComplexGeometry
