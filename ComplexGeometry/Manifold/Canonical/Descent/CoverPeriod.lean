module

public import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod
public import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import ComplexGeometry.Manifold.Canonical.Ring.RingPullback
import ComplexGeometry.Manifold.Canonical.Section.PowerIdentity
import ComplexGeometry.Manifold.Covering.FiniteCover

/-!
# Nonvanishing and periods under finite unramified covers

The norm of a nonzero section is nonzero on a connected cover. This permits
descent of effectivity in any integer degree after multiplication by the
number of sheets. In Kodaira dimension zero this bounds the change of period
even when the section defining the period has a nonempty zero divisor.
-/

public section

open Set Function
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  {φ : M → N} {d : ℕ}

namespace HasLocalSheets

variable (h : HasLocalSheets E φ d)

include h in
theorem dense_fiber_subset {S : Set M} (ho : IsOpen S) (hd : Dense S) :
    Dense {y | ∀ x, φ x = y → x ∈ S} := by
  apply dense_iff_inter_open.mpr
  intro V hV hVne
  obtain ⟨y, hy⟩ := hVne
  obtain ⟨U, σ, hU, hyU, hs, he⟩ := h y
  have aux (t : Finset (Fin d)) : ∀ W : Set N, IsOpen W → W.Nonempty → W ⊆ U →
      ∃ z ∈ W, ∀ i ∈ t, σ i z ∈ S := by
    induction t using Finset.induction_on with
    | empty => exact fun _ _ hne _ ↦ ⟨_, hne.some_mem, by simp⟩
    | @insert i t _ ih =>
      intro W hW hne hsub
      have hi := (hs i).isLocalHomeomorphOn
      have him : IsOpen (σ i '' W) := by
        apply isOpen_iff_mem_nhds.mpr
        rintro _ ⟨z, hz, rfl⟩
        rw [← hi.map_nhds_eq (hsub hz)]
        exact Filter.image_mem_map (hW.mem_nhds hz)
      obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hd.inter_open_nonempty _ him (hne.image _)
      have hpre := (hi.continuousOn.mono hsub).isOpen_inter_preimage hW ho
      obtain ⟨w, ⟨hw, hw'⟩, ht⟩ :=
        ih _ hpre ⟨z, hz, hz'⟩ (inter_subset_left.trans hsub)
      exact ⟨w, hw, by simpa using And.intro (show σ i w ∈ S from hw') ht⟩
  obtain ⟨z, ⟨hz, hzU⟩, ht⟩ := aux Finset.univ _ (hV.inter hU) ⟨y, hy, hyU⟩ inter_subset_right
  refine ⟨z, hz, ?_⟩
  intro x hx
  obtain ⟨e, he⟩ := he z hzU
  obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
  simpa only [← he i, hi] using ht i (Finset.mem_univ i)

end HasLocalSheets

variable [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, E) ∞ N] [FiniteDimensional ℂ E]
  [ConnectedSpace M] (hφ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)

theorem HasLocalSheets.normSection_ne_zero (h : HasLocalSheets E φ d)
    {m : ℤ} {g : canonicalPower E M m} (hg : g ≠ 0) : h.normSection hφ g ≠ 0 := by
  have hd := h.dense_fiber_subset (isOpen_nonzero_canonicalPower g.property)
    (dense_nonzero_canonicalPower g.property (fun he ↦ hg (Subtype.ext he)))
  have : Nonempty N := Nonempty.map φ inferInstance
  obtain ⟨y, hy⟩ := hd.nonempty
  exact fun he ↦ (h.normSection_ne_zero_iff hφ g y).mpr hy
    (congrFun (congrArg Subtype.val he) y)

include hφ in
theorem HasLocalSheets.canonicalPower_ne_bot_mul (h : HasLocalSheets E φ d)
    {m : ℤ} (hm : canonicalPower E M m ≠ ⊥) :
    canonicalPower E N (m * (d : ℤ)) ≠ ⊥ := by
  obtain ⟨g, hg, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  let f : canonicalPower E M m := ⟨g, hg⟩
  intro hz
  exact h.normSection_ne_zero hφ (g := f) (fun he ↦ hne (congrArg Subtype.val he))
    (Subtype.ext ((Submodule.eq_bot_iff _).mp hz _ (h.normSection hφ f).property))

variable [CompactSpace M] [T2Space M] [T2Space N] [PreconnectedSpace N]

include hφ in
theorem canonicalPower_ne_bot_mul_card_fiber {m : ℤ}
    (hm : canonicalPower E M m ≠ ⊥) (y : N) :
    canonicalPower E N (m * (Nat.card {x : M // φ x = y} : ℤ)) ≠ ⊥ := by
  obtain ⟨d, _, hd⟩ := exists_finite_local_sheets hφ
  have h : HasLocalSheets E φ d := hd
  rw [h.card_fiber]
  exact h.canonicalPower_ne_bot_mul hφ hm

include hφ in
theorem exists_negative_section_of_cover (hm : canonicalPower E M (-1) ≠ ⊥) :
    ∃ d : ℕ, 0 < d ∧ canonicalPower E N (-(d : ℤ)) ≠ ⊥ := by
  obtain ⟨d, hd, h⟩ := exists_finite_local_sheets hφ
  refine ⟨d, hd, ?_⟩
  simpa using (show HasLocalSheets E φ d from h).canonicalPower_ne_bot_mul hφ hm

include hφ in
theorem firstPluricanonicalDegree_dvd_of_cover (hk : kodairaDimension E M ≤ 0) :
    firstPluricanonicalDegree E M ∣ firstPluricanonicalDegree E N := by
  have hs := surjective_of_compact_localDiffeomorph hφ
  have : ConnectedSpace N := hs.connectedSpace hφ.contMDiff.continuous
  have : CompactSpace N := hs.compactSpace hφ.contMDiff.continuous
  apply (plurigenus_pos_iff_firstPluricanonicalDegree_dvd E M hk _).mp
  exact lt_of_lt_of_le (plurigenus_firstPluricanonicalDegree_pos E N)
    (plurigenus_le_of_surjective hφ.contMDiff hs _)

include hφ in
theorem firstPluricanonicalDegree_dvd_mul_card_fiber (hk : kodairaDimension E M ≤ 0)
    (y : N) :
    firstPluricanonicalDegree E N ∣
      firstPluricanonicalDegree E M * Nat.card {x : M // φ x = y} := by
  have hs := surjective_of_compact_localDiffeomorph hφ
  have : ConnectedSpace N := hs.connectedSpace hφ.contMDiff.continuous
  have : CompactSpace N := hs.compactSpace hφ.contMDiff.continuous
  have hk' : kodairaDimension E N ≤ 0 := (kodairaDimension_le_of_surjective hφ.contMDiff hs).trans hk
  apply (plurigenus_pos_iff_firstPluricanonicalDegree_dvd E N hk' _).mp
  have hp := plurigenus_firstPluricanonicalDegree_pos E M
  rw [Nat.pos_iff_ne_zero, Ne, plurigenus_eq_zero_iff] at hp ⊢
  rw [Nat.cast_mul]
  exact canonicalPower_ne_bot_mul_card_fiber hφ hp y

end ComplexGeometry
