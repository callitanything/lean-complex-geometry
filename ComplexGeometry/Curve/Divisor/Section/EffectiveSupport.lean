module

public import ComplexGeometry.LineBundle.Picard.Basic
public import ComplexGeometry.LineBundle.Section.Identity

/-!
# Classes of line bundles with an effective divisor supported on a set
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PicardGroup

variable (E : Type*) {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Classes with a nonzero section having no zeros outside the prescribed set. -/
def effectiveOn (Z : Set M) : Set (PicardGroup E M) :=
  {a | ∃ (ι : Type) (L : LineCocycle E M ι) (s : L.sections),
    s ≠ 0 ∧ (∀ x, s.val x = 0 → x ∈ Z) ∧ L.picardClass = a}

variable {E} {Z T : Set M} {ι : Type} {L : LineCocycle E M ι} {s : L.sections}

theorem mem_effectiveOn (hs : s ≠ 0) (hsZ : ∀ x, s.val x = 0 → x ∈ Z) :
    L.picardClass ∈ effectiveOn E Z := by
  exact ⟨ι, L, s, hs, hsZ, rfl⟩

theorem effectiveOn_mono (h : Z ⊆ T) : effectiveOn E Z ⊆ effectiveOn E T := by
  rintro a ⟨ι, L, s, hs, hsZ, rfl⟩
  exact ⟨ι, L, s, hs, fun x hx ↦ h (hsZ x hx), rfl⟩

theorem mul_mem_effectiveOn [PreconnectedSpace M] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ, E) ∞ M] {a b : PicardGroup E M}
    (ha : a ∈ effectiveOn E Z) (hb : b ∈ effectiveOn E T) :
    a * b ∈ effectiveOn E (Z ∪ T) := by
  obtain ⟨ι, L, s, hs, hsZ, rfl⟩ := ha
  obtain ⟨κ, K, t, ht, htT, rfl⟩ := hb
  have hn : {x | s.val x ≠ 0}.Nonempty := by
    by_contra h
    apply hs
    apply Subtype.ext
    funext x
    by_contra hx
    exact h ⟨x, hx⟩
  obtain ⟨x, hxs, hxt⟩ := (K.dense_nonzero ht).inter_open_nonempty
    {x | s.val x ≠ 0} (L.isOpen_nonzero s) hn
  have hp : L.tensorSections K s t ≠ 0 := by
    intro h
    have hh := congrFun (congrArg Subtype.val h) x
    change s.val x * t.val x = 0 at hh
    exact (mul_ne_zero hxs hxt) hh
  refine ⟨ι × κ, L.tensor K, L.tensorSections K s t, hp, ?_, LineCocycle.picardClass_tensor L K⟩
  intro x hx
  change s.val x * t.val x = 0 at hx
  rcases mul_eq_zero.mp hx with h | h
  · exact Or.inl (hsZ x h)
  · exact Or.inr (htT x h)

end PicardGroup

end ComplexGeometry
