module

import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatioExistence
import ComplexGeometry.Fibration.Evaluation.Ratio.FirstFiberOrder
import ComplexGeometry.Fibration.VerticalDivisor.WholeFiberOrder
import ComplexGeometry.Divisor.Weight.WeightedValues
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatioUnique

/-!
# The support and positivity of a fiber ratio

The ratio vanishes if the section survives at even one point of the
fiber. It can be positive when its integral part is still zero.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

section

variable {E M B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  {L : LineCocycle E M ι} {s : L.sections}
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p} {b : B} {q : ℚ}

theorem HasFiberRatioAt.eq_zero_iff (h : HasFiberRatioAt hp s b q) (hb : b ∈ range p) :
    q = 0 ↔ ∃ x, p x = b ∧ s.val x ≠ 0 := by
  classical
  rcases h with ⟨rfl, hs⟩ | ⟨U, hbU, hchart, t, ht, J, hJ, hne, κ, A, v, m, a,
      hT, hu, harcs, hm, hq⟩
  · constructor
    · intro _
      obtain ⟨x, hx⟩ := hb
      exact ⟨x, hx, hs x hx⟩
    · intro _
      rfl
  · let : Fintype J := hJ
    let : Nonempty J := hne
    constructor
    · intro hz
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty : (Finset.univ : Finset J).Nonempty)
        (fun j ↦ (a j : ℚ) / m j)
      have haj : a j = 0 := by
        have hh : (a j : ℚ) / m j = 0 := hj.symm.trans (hq.symm.trans hz)
        have hmj : (m j : ℚ) ≠ 0 := by exact_mod_cast (hm j).ne'
        have : (a j : ℚ) = 0 := (div_eq_zero_iff.mp hh).resolve_right hmj
        exact_mod_cast this
      obtain ⟨c, hc, hcj, hother⟩ := harcs j
      have hTzero : (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)).val (c 0) = 0 := by
        by_contra hn
        have ho := (orderAlong_eq_zero hc).mpr hn
        rw [hT.orderAlong hc hcj hother] at ho
        have hmj : m j = 0 := by exact_mod_cast ho
        exact (hm j).ne' hmj
      have hbase : p (c 0).val = b := by
        change t ⟨p (c 0).val, (c 0).property⟩ = 0 at hTzero
        rw [ht] at hTzero
        exact (curveParameter_eq_zero_iff (hchart (c 0).property)).mp hTzero
      have hval : (L.toOpen (fiberTube hp.continuous U) s).val (c 0) ≠ 0 := by
        apply (hu.ne_zero_iff (c 0)).mpr
        intro k hk
        by_cases hkj : k = j
        · subst k
          exact (hk haj).elim
        · exact hother k hkj
      exact ⟨(c 0).val, hbase, hval⟩
    · rintro ⟨x, hx, hsx⟩
      have hxU : p x ∈ U := hx ▸ hbU
      let y : fiberTube hp.continuous U := ⟨x, hxU⟩
      have hscalar : (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)).val y = 0 := by
        change t ⟨p x, hxU⟩ = 0
        rw [ht]
        change curveParameter b (p x) = 0
        rw [hx, curveParameter_self]
      have hvzero : ∃ j, (v j).val y = 0 := by
        by_contra hh
        have hnon : (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)).val y ≠ 0 := by
          apply (hT.ne_zero_iff y).mpr
          intro j hj
          exact fun hz ↦ hh ⟨j, hz⟩
        exact hnon hscalar
      obtain ⟨j, hj⟩ := hvzero
      have hay : ∀ k, a k ≠ 0 → (v k).val y ≠ 0 := (hu.ne_zero_iff y).mp hsx
      have haj : a j = 0 := by
        by_contra hne
        exact hay j hne hj
      apply le_antisymm
      · rw [hq]
        calc
          Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (a j : ℚ) / m j) ≤ (a j : ℚ) / m j :=
            Finset.inf'_le _ (Finset.mem_univ j)
          _ = 0 := by simp [haj]
      · rw [hq]
        apply Finset.le_inf'
        intro k hk
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem HasFiberRatioAt.pos_iff (h : HasFiberRatioAt hp s b q) (hb : b ∈ range p) :
    0 < q ↔ ∀ x, p x = b → s.val x = 0 := by
  constructor
  · intro hq x hx
    by_contra hn
    have hzero := (h.eq_zero_iff hb).mpr ⟨x, hx, hn⟩
    linarith
  · intro hs
    have hne : q ≠ 0 := by
      intro hzero
      obtain ⟨x, hx, hn⟩ := (h.eq_zero_iff hb).mp hzero
      exact hn (hs x hx)
    exact lt_of_le_of_ne h.nonneg (Ne.symm hne)

end

variable {E ι : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle E M ι} {s : L.sections}
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) {b : B}

theorem existsUnique_hasFiberRatioAt_iff (ho : IsOpenMap p) (hpr : IsProperMap p)
    (hsur : Surjective p) :
    (∃! q, HasFiberRatioAt hp s b q) ↔
      ∀ᶠ c in 𝓝[≠] b, ∀ x, p x = c → s.val x ≠ 0 := by
  constructor
  · rintro ⟨q, hq, _⟩
    exact (hq.order_one ho hpr.isClosedMap hsur).eventually_ne_zero
  · intro hs
    have hbase : ∀ᶠ c in 𝓝 b, c ≠ b → ∀ x, p x = c → s.val x ≠ 0 := by
      simpa only [mem_compl_iff, mem_singleton_iff] using (eventually_nhdsWithin_iff.mp hs)
    have hlocal : ∀ x, p x = b → ∀ᶠ y in 𝓝 x, s.val y = 0 → p y = b := by
      intro x hx
      have hnear := (hp.continuous.tendsto x).eventually (by simpa only [hx] using hbase)
      filter_upwards [hnear] with y hy hzero
      by_contra hne
      exact (hy hne y rfl) hzero
    obtain ⟨q, hq⟩ := exists_hasFiberRatioAt_of_local_support hp ho hpr.isClosedMap
      (hpr.isCompact_preimage isCompact_singleton) hlocal
    exact ⟨q, hq, fun q' hq' ↦ hq'.unique hq ho hpr.isClosedMap hsur⟩

end ComplexGeometry.LineCocycle
