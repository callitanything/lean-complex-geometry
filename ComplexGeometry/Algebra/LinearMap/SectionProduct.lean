module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension of products of spaces of sections

After choosing frames at each point, sections of line bundles are scalar functions.
For two finite-dimensional linear systems on which products of nonzero sections
are nonzero, the product system has dimension at least the sum of the dimensions
minus one. We impose vanishing at a common non-base point and induct on the
dimension of the first space. No algebraic closure assumption is needed.
-/

public section

open Module

namespace ComplexGeometry

variable {K X : Type*} [Field K] {A B C : Submodule K (X → K)}

private def vanishingAt (A : Submodule K (X → K)) (x : X) : Submodule K (X → K) :=
  (LinearMap.ker ((LinearMap.proj (R := K) (φ := fun _ : X ↦ K) x).domRestrict A)).map A.subtype

private theorem mem_vanishingAt {x : X} {f : X → K} :
    f ∈ vanishingAt A x ↔ f ∈ A ∧ f x = 0 := by
  constructor
  · rintro ⟨⟨f, hf⟩, hx, rfl⟩
    exact ⟨hf, hx⟩
  · rintro ⟨hf, hx⟩
    exact ⟨⟨f, hf⟩, hx, rfl⟩

private theorem finrank_vanishingAt [FiniteDimensional K A] {x : X}
    {f : X → K} (hf : f ∈ A) (hx : f x ≠ 0) :
    1 + finrank K (vanishingAt A x) = finrank K A := by
  let ev : A →ₗ[K] K := (LinearMap.proj x).domRestrict A
  have h : LinearMap.range ev = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    refine ⟨(y / f x) • (⟨f, hf⟩ : A), ?_⟩
    exact div_mul_cancel₀ _ hx
  rw [vanishingAt, Submodule.finrank_map_subtype_eq]
  have hh := ev.finrank_range_add_finrank_ker
  rw [h, finrank_top, finrank_self] at hh
  exact hh

/-- The dimension inequality for products of linear systems, in vector-space
dimensions. The hypotheses require a nonempty system in each factor. -/
theorem finrank_add_le_of_section_mul [FiniteDimensional K A] [FiniteDimensional K B]
    [FiniteDimensional K C] (ha : A ≠ ⊥) (hb : B ≠ ⊥)
    (hmem : ∀ f ∈ A, ∀ g ∈ B, f * g ∈ C)
    (hne : ∀ f ∈ A, ∀ g ∈ B, f ≠ 0 → g ≠ 0 → f * g ≠ 0) :
    finrank K A + finrank K B ≤ finrank K C + 1 := by
  generalize hd : finrank K A = d
  induction d using Nat.strong_induction_on generalizing A C with
  | ind d ih =>
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
    by_cases hd1 : d ≤ 1
    · let L : B →ₗ[K] C :=
        { toFun := fun g ↦ ⟨f * g.val, hmem _ hf _ g.property⟩
          map_add' := fun g g' ↦ Subtype.ext (mul_add f g.val g'.val)
          map_smul' := fun c g ↦ Subtype.ext (funext fun x ↦ mul_left_comm (f x) c (g.val x)) }
      have hi : Function.Injective L := by
        apply LinearMap.ker_eq_bot.mp
        apply (Submodule.eq_bot_iff _).mpr
        intro g hg
        by_contra hg0
        exact hne _ hf _ g.property hf0 (fun e ↦ hg0 (Subtype.ext e))
          (congrArg Subtype.val (LinearMap.mem_ker.mp hg))
      have := LinearMap.finrank_le_finrank_of_injective hi
      omega
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    obtain ⟨x, hx⟩ := Function.ne_iff.mp (hne _ hf _ hg hf0 hg0)
    change f x * g x ≠ 0 at hx
    have had := finrank_vanishingAt hf (left_ne_zero_of_mul hx)
    have hcd := finrank_vanishingAt (hmem _ hf _ hg) (x := x) hx
    have ha' : vanishingAt A x ≠ ⊥ := by
      intro he
      rw [he, finrank_bot] at had
      omega
    have : FiniteDimensional K (vanishingAt A x) :=
      Submodule.finiteDimensional_of_le (show vanishingAt A x ≤ A from
        fun _ h ↦ (mem_vanishingAt.mp h).1)
    have : FiniteDimensional K (vanishingAt C x) :=
      Submodule.finiteDimensional_of_le (show vanishingAt C x ≤ C from
        fun _ h ↦ (mem_vanishingAt.mp h).1)
    have hrec := ih (finrank K (vanishingAt A x)) (by omega)
      (A := vanishingAt A x) (C := vanishingAt C x) ha'
      (fun u hu v hv ↦ mem_vanishingAt.mpr
        ⟨hmem _ (mem_vanishingAt.mp hu).1 _ hv, by
          rw [Pi.mul_apply, (mem_vanishingAt.mp hu).2, zero_mul]⟩)
      (fun u hu ↦ hne u (mem_vanishingAt.mp hu).1) rfl
    omega

end ComplexGeometry
