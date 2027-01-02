module

public import ComplexGeometry.Surface.Bielliptic.Group.Data
public import ComplexGeometry.Surface.Bielliptic.Group.AxisLattice
public import ComplexGeometry.Surface.Bielliptic.Group.Type
import ComplexGeometry.Algebra.Lattice.Rotation.RotationSum

/-!
# Splitting the lattice into its axes and one mixed period
-/

public section

namespace ComplexGeometry

variable (L : Submodule ℤ (ℂ × ℂ)) {u v : ℂ} (huv : (u, v) ∈ L)

theorem mem_axes_iff {x : ℂ × ℂ} :
    x ∈ (axisPeriods L).prod (verticalPeriods L) ↔ x ∈ L ∧ x.1 ∈ axisPeriods L := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, h₁⟩
    have ha : (x.1, (0 : ℂ)) ∈ L := h₁
    have hb : ((0 : ℂ), x.2) ∈ L := h₂
    simpa [Prod.mk_add_mk] using L.add_mem ha hb
  · rintro ⟨h, h₁⟩
    refine ⟨h₁, ?_⟩
    have he : x - (x.1, (0 : ℂ)) = (0, x.2) := by ext <;> simp
    change ((0 : ℂ), x.2) ∈ L
    exact he ▸ L.sub_mem h ((mem_axisPeriods L).mp h₁)

include huv in
theorem multiple_mixed (k : ℕ) : (k • u, k • v) ∈ L := by
  exact L.nsmul_mem huv k

include huv in
theorem mixed_orders (k : ℕ) :
    k • v ∈ verticalPeriods L ↔ addOrderOf ((axisPeriods L).mkQ u) ∣ k := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  have hm := multiple_mixed L huv k
  constructor
  · intro h
    have hv : ((0 : ℂ), k • v) ∈ L := h
    exact (mem_axisPeriods L).mpr (by simpa [Prod.mk_sub_mk] using L.sub_mem hm hv)
  · intro h
    exact ((mem_axes_iff L).mpr ⟨hm, h⟩).2

include huv in
theorem decompose_mixed
    (hg : ∀ t ∈ mixedPeriods L, ∃ k : ℕ, t = k • (axisPeriods L).mkQ u) (x : ℂ × ℂ) :
    x ∈ L ↔ ∃ k : ℕ, x - (k • u, k • v) ∈ (axisPeriods L).prod (verticalPeriods L) := by
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := hg _ ((mem_mixedPeriods L).mpr ⟨x.2, hx⟩)
    rw [← map_nsmul] at hk
    exact ⟨k, (mem_axes_iff L).mpr ⟨L.sub_mem hx (multiple_mixed L huv k),
      (Submodule.Quotient.eq (axisPeriods L)).mp hk⟩⟩
  · rintro ⟨k, hk⟩
    simpa using L.add_mem ((mem_axes_iff L).mp hk).1 (multiple_mixed L huv k)

variable {n : ℕ} {c b : ℂ} (hc : IsPrimitiveRoot c n) (h : ∀ x ∈ L, (x.1, c * x.2) ∈ L)
  (hb : n • b ∈ axisPeriods L)
  (hfree : ∀ k : ℕ, (axisPeriods L).mkQ (k • b) ∈ mixedPeriods L → n ∣ k)

include huv hb hfree in
theorem independent_mixed (k l : ℕ) :
    k • b + l • u ∈ axisPeriods L ↔ n ∣ k ∧ addOrderOf ((axisPeriods L).mkQ u) ∣ l := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  have hx (hk : n ∣ k) : k • b ∈ axisPeriods L := by
    obtain ⟨t, rfl⟩ := hk
    rw [mul_comm, mul_smul]
    exact (axisPeriods L).nsmul_mem hb t
  constructor
  · intro h
    have he : (k • b, -(l • v)) ∈ L := by
      simpa [Prod.mk_sub_mk] using L.sub_mem ((mem_axisPeriods L).mp h) (multiple_mixed L huv l)
    have hk := hfree k ((mem_mixedPeriods L).mpr ⟨_, he⟩)
    exact ⟨hk, by simpa using (axisPeriods L).sub_mem h (hx hk)⟩
  · rintro ⟨hk, hl⟩
    exact (axisPeriods L).add_mem (hx hk) hl

include hc h hb hfree in
theorem exists_bielliptic_lattice [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) :
    ∃ (m : ℕ) (d : BiellipticData n m), BiellipticType n m ∧ d.c = c ∧ d.b = b ∧
      ∀ x : ℂ × ℂ, x ∈ L ↔ ∃ l : ℕ, x - (l • d.u, l • d.v) ∈ d.lattice := by
  obtain ⟨t, ht, hm, hg⟩ := exists_mixed_generator L hc h hb hfree hn
  obtain ⟨u, rfl⟩ := (axisPeriods L).mkQ_surjective t
  obtain ⟨v, hv⟩ := (mem_mixedPeriods L).mp ht
  have := full_axisPeriods L (by omega : 0 < n)
    (horizontal_multiple_mem_of_rotation L (hc.ne_one hm.one_lt) hc.pow_eq_one h)
  have := full_verticalPeriods L (hc.ne_one hm.one_lt) h
  have hf : c * v - v ∈ verticalPeriods L := by
    change ((0 : ℂ), c * v - v) ∈ L
    simpa [Prod.mk_sub_mk] using L.sub_mem (h (u, v) hv) hv
  let d : BiellipticData n (addOrderOf ((axisPeriods L).mkQ u)) :=
    { base := axisPeriods L
      fiber := verticalPeriods L
      b := b, u := u, v := v, c := c
      nontrivial := hm.one_lt
      positive := hm.pos
      primitive := hc
      preserves := fun z hz ↦ h (0, z) hz
      fixed := hf
      independent := independent_mixed L hv hb hfree
      period := mixed_orders L hv }
  refine ⟨_, d, hm, rfl, rfl, decompose_mixed L hv ?_⟩
  intro z hz
  obtain ⟨k, _, h⟩ := hg z hz
  exact ⟨k, h⟩

end ComplexGeometry
