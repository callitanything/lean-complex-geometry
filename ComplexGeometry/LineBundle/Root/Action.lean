module

public import ComplexGeometry.LineBundle.Root.Basic
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The action of the roots of unity on the space of roots of a frame
-/

@[expose] public noncomputable section

open Bundle Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

instance instMulAction : MulAction (rootsOfUnity n ℂ) (L.Root s hn hs) where
  smul ζ r := ⟨r.base, (ζ.val : ℂ) * r.value, by
    rw [mul_pow, (mem_rootsOfUnity' _ _).mp ζ.property, one_mul, r.equation]
  ⟩
  one_smul := by
    intro r
    exact Root.ext rfl (one_mul _)
  mul_smul := by
    intro a b r
    exact Root.ext rfl (mul_assoc _ _ _)

@[simp]
theorem base_smul (ζ : rootsOfUnity n ℂ) (r : L.Root s hn hs) :
    (ζ • r).base = r.base := by
  rfl

@[simp]
theorem value_smul (ζ : rootsOfUnity n ℂ) (r : L.Root s hn hs) :
    (ζ • r).value = (ζ.val : ℂ) * r.value := by
  rfl

theorem coord_smul (ζ : rootsOfUnity n ℂ) (i : ι) (r : L.Root s hn hs) :
    coord i (ζ • r) = (ζ.val : ℂ) * coord i r := by
  rw [coord, coord, value_smul, base_smul, mul_left_comm]

theorem smul_injective (r : L.Root s hn hs) : Injective fun ζ : rootsOfUnity n ℂ ↦ ζ • r := by
  intro a b h
  exact Subtype.ext (Units.ext (mul_right_cancel₀ r.value_ne_zero (congrArg value h)))

theorem existsUnique_smul {r t : L.Root s hn hs} (h : r.base = t.base) :
    ∃! ζ : rootsOfUnity n ℂ, ζ • r = t := by
  let u := Units.mk0 (t.value / r.value) (div_ne_zero t.value_ne_zero r.value_ne_zero)
  have hu : u ∈ rootsOfUnity n ℂ := by
    rw [mem_rootsOfUnity']
    change (t.value / r.value) ^ n = 1
    rw [div_pow, t.equation, r.equation, h, div_self (hs t.base)]
  have he : (⟨u, hu⟩ : rootsOfUnity n ℂ) • r = t :=
    Root.ext h (div_mul_cancel₀ _ r.value_ne_zero)
  exact ⟨_, he, fun _ hb ↦ smul_injective r (hb.trans he.symm)⟩

theorem card_fiber (y : M) :
    Nat.card {r : L.Root s hn hs // r.base = y} = n := by
  obtain ⟨r, rfl⟩ := surjective_base (hn := hn) (hs := hs) y
  let f : rootsOfUnity n ℂ → {t : L.Root s hn hs // t.base = r.base} :=
    fun ζ ↦ ⟨ζ • r, rfl⟩
  have h : Bijective f := by
    refine ⟨fun _ _ he ↦ smul_injective r (congrArg Subtype.val he), ?_⟩
    rintro ⟨t, ht⟩
    obtain ⟨ζ, he, _⟩ := existsUnique_smul ht.symm
    exact ⟨ζ, Subtype.ext he⟩
  let : NeZero n := ⟨hn.ne'⟩
  exact (Nat.card_congr (Equiv.ofBijective f h).symm).trans (Complex.card_rootsOfUnity n)

instance instContinuousConstSMul : ContinuousConstSMul (rootsOfUnity n ℂ) (L.Root s hn hs) := by
  refine ⟨fun ζ ↦ continuous_iff_continuousAt.mpr fun r ↦ ?_⟩
  have hp := L.mem_domain r.base
  apply (continuousAt_iff (i := L.indexAt r.base) hp).mpr
  refine ⟨continuous_base.continuousAt, ?_⟩
  exact (continuousAt_const.mul (continuousAt_coord (r := r) hp)).congr_of_eventuallyEq
    (.of_forall fun t ↦ coord_smul ζ _ t)

end ComplexGeometry.LineCocycle.Root
