module

import ComplexGeometry.Sheaf.Period.Gluing.IntegralGluing
public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections

/-!
# Gluing an integral section specified by a local condition near each point
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter

namespace ComplexGeometry

open DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X]
  (p : C(X, B)) (hp : IsProperMap p) {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

theorem existsUnique_integralFirstSection_of_eventually
    (Q : ∀ b : U, fiberCohomology p b.val ℤ → Prop)
    (hu : ∀ b x y, Q b x → Q b y → x = y)
    (hl : ∀ b : U, ∃ (V : Opens B) (e : V ≤ U) (hb : b.val ∈ V)
      (t : integralFirstSections p V), ∀ᶠ a in 𝓝 (⟨b.val, hb⟩ : V),
        Q ⟨a.val, e a.property⟩ (integralFirstValue p hp a.val a.property t)) :
    ∃! s : integralFirstSections p U, ∀ b : U,
      Q b (integralFirstValue p hp b.val b.property s) := by
  apply existsUnique_integralFirstSection_of_local p hp Q hu
  intro b
  obtain ⟨V, e, hb, t, ht⟩ := hl b
  obtain ⟨A, hA, hAo, hbA⟩ := mem_nhds_iff.mp ht
  let W : Opens B := ⟨Subtype.val '' A, V.isOpen.isOpenMap_subtypeVal _ hAo⟩
  have hWV : W ≤ V := by
    rintro x ⟨a, ha, rfl⟩
    exact a.property
  have hbW : b.val ∈ W := ⟨⟨b.val, hb⟩, hbA, rfl⟩
  refine ⟨W, hWV.trans e, hbW, integralFirstRestrict p hWV t, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨a, ha, rfl⟩ := hy
  have hqa := hA ha
  change Q ⟨a.val, e a.property⟩ (integralFirstValue p hp a.val a.property t) at hqa
  simpa only [integralFirstValue_restrict] using hqa

end ComplexGeometry
