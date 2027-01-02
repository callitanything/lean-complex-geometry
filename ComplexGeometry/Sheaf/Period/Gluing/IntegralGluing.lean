module

public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantGluing

/-!
# Gluing integral sections on an arbitrary open by a condition on each fiber
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

open DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X]
  (p : C(X, B)) (hp : IsProperMap p) {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

theorem existsUnique_integralFirstSection_of_local
    (Q : ∀ b : U, fiberCohomology p b.val ℤ → Prop)
    (hu : ∀ b x y, Q b x → Q b y → x = y)
    (hl : ∀ b : U, ∃ (V : Opens B) (e : V ≤ U), b.val ∈ V ∧
      ∃ s : integralFirstSections p V, ∀ a : V,
        Q ⟨a.val, e a.property⟩ (integralFirstValue p hp a.val a.property s)) :
    ∃! s : integralFirstSections p U, ∀ b : U,
      Q b (integralFirstValue p hp b.val b.property s) := by
  classical
  choose W e hw t ht using hl
  let z (b : U) : fiberCohomology p b.val ℤ :=
    integralFirstValue p hp b.val (hw b) (t b)
  have hz (b : U) : Q b (z b) := ht b ⟨b.val, hw b⟩
  let J := injectiveResolution (GX (TopCat.of X) ℤ)
  have hlocal : ∀ b : U, ∃ (V : Opens B) (d : V ≤ U), b.val ∈ V ∧
      ∃ s : integralFirstSections p V, ∀ a : V,
        constantValue p J hp a.val a.property s = z ⟨a.val, d a.property⟩ := by
    intro b
    refine ⟨W b, e b, hw b, t b, ?_⟩
    intro a
    exact hu _ _ _ (ht b a) (hz ⟨a.val, e b a.property⟩)
  obtain ⟨s, hs, hsuniq⟩ := existsUnique_constantSection p J hp z hlocal
  refine ⟨s, ?_, ?_⟩
  · intro b
    rw [hs b]
    exact hz b
  · intro t' ht'
    apply hsuniq t'
    intro b
    exact hu b _ _ (ht' b) (hz b)

end ComplexGeometry
