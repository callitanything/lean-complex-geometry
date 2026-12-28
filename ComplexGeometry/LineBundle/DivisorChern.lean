module

public import ComplexGeometry.LineBundle.CurveDegree
public import ComplexGeometry.LineBundle.PicardChern
public import ComplexGeometry.LineBundle.ChernPeriods

/-!
# Integral Chern classes as sums of point classes on compact curves

The calculation retains the integral classes before evaluation. No
orientation or choice of a generator of homology enters the formulas.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open ANNS.AlgebraicTopology

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]

namespace CurveDivisor

omit [ConnectedSpace B] in
theorem firstChern_line (D : locallyFinsupp B ℤ) :
    (line D).firstChern = ∑ᶠ b, D b • (line (point b)).firstChern := by
  classical
  let F : locallyFinsupp B ℤ →+ SingularCohomology B ℤ 2 :=
    MonoidHom.toAdditive ((PicardGroup.firstChern ℂ B).comp (toPicard B))
  have hF (D : locallyFinsupp B ℤ) : F D = (line D).firstChern := by
    exact congrArg Multiplicative.toAdd (PicardGroup.firstChern_picardClass (line D))
  have hsingle (b : B) : locallyFinsuppWithin.single b (D b) = D b • point b := by
    ext x
    by_cases hx : x = b
    · subst x
      simp [point, locallyFinsuppWithin.single_apply]
    · simp [point, locallyFinsuppWithin.single_apply, hx]
  have hsum : (∑ b ∈ D.finite_support.toFinset, D b • point b) = D := by
    simp_rw [← hsingle]
    exact locallyFinsuppWithin.sum_apply_smul_single_eq_self_on_univ D.finite_support
  have hsupport : Function.support (fun b ↦ D b • (line (point b)).firstChern) ⊆
      (D.finite_support.toFinset : Set B) := by
    intro b hb
    by_contra hnot
    have hz : D b = 0 := by simpa using hnot
    apply hb
    simp [hz]
  rw [finsum_eq_sum_of_support_subset _ hsupport]
  calc
    (line D).firstChern = F D := (hF D).symm
    _ = F (∑ b ∈ D.finite_support.toFinset, D b • point b) := congrArg F hsum.symm
    _ = ∑ b ∈ D.finite_support.toFinset, F (D b • point b) := map_sum F _ _
    _ = ∑ b ∈ D.finite_support.toFinset, D b • (line (point b)).firstChern := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [map_zsmul, hF]

omit [ConnectedSpace B] in
theorem chernPeriods_line (D : locallyFinsupp B ℤ) (u : IntegralHomology B 2) :
    (line D).chernPeriods u = ∑ᶠ b, D b * (line (point b)).chernPeriods u := by
  let F := fun b ↦ D b • (line (point b)).firstChern
  have hf : Function.HasFiniteSupport F := D.finite_support.subset (by
    intro b hb
    by_contra hn
    have hz : D b = 0 := by simpa using hn
    apply hb
    simp [F, hz])
  change evalSingular B ℤ 2 (line D).firstChern u = _
  rw [firstChern_line, ← LinearMap.flip_apply, map_finsum _ hf]
  apply finsum_congr
  intro b
  simp [F, LineCocycle.chernPeriods]

end CurveDivisor

open CurveDivisor

namespace LineCocycle

theorem firstChern_eq_finsum {ι : Type*} (L : LineCocycle ℂ B ι) :
    L.firstChern = ∑ᶠ b, (PicardGroup.representingDivisor L.picardClass) b •
      (line (point b)).firstChern := by
  let D := PicardGroup.representingDivisor L.picardClass
  have he : (line D).picardClass = L.picardClass := PicardGroup.picardClass_representingDivisor _
  obtain ⟨e⟩ := (picardClass_eq_iff _ _).mp he
  exact e.firstChern_eq.symm.trans (firstChern_line D)

theorem chernPeriods_eq_finsum {ι : Type*} (L : LineCocycle ℂ B ι) (u : IntegralHomology B 2) :
    L.chernPeriods u = ∑ᶠ b, (PicardGroup.representingDivisor L.picardClass) b *
      (line (point b)).chernPeriods u := by
  let D := PicardGroup.representingDivisor L.picardClass
  have he : (line D).picardClass = L.picardClass := PicardGroup.picardClass_representingDivisor _
  obtain ⟨e⟩ := (picardClass_eq_iff _ _).mp he
  have hh : L.chernPeriods u = (line D).chernPeriods u := by
    change evalSingular B ℤ 2 L.firstChern u = evalSingular B ℤ 2 (line D).firstChern u
    rw [e.firstChern_eq]
  exact hh.trans (chernPeriods_line D u)

theorem chernPeriods_eq_mul_degree_iff (u : IntegralHomology B 2) (a : ℤ) :
    (∀ {ι : Type} (L : LineCocycle ℂ B ι), L.chernPeriods u = a * L.degree) ↔
      ∀ b : B, (line (point b)).chernPeriods u = a := by
  constructor
  · intro h b
    have hh := h (line (point b))
    rw [degree_divisor, degree_point, mul_one] at hh
    exact hh
  · intro h ι L
    let D := PicardGroup.representingDivisor L.picardClass
    have hdeg : CurveDivisor.degree D = L.degree := by
      rw [← degree_divisor D]
      exact degree_eq_of_picardClass (PicardGroup.picardClass_representingDivisor _)
    rw [L.chernPeriods_eq_finsum u, ← hdeg]
    have he : (∑ᶠ b, D b * (line (point b)).chernPeriods u) = ∑ᶠ b, a * D b := by
      apply finsum_congr
      intro b
      rw [h b, mul_comm]
    rw [he]
    change (∑ᶠ b, a * D b) = a * ∑ᶠ b, D b
    have hs : Function.HasFiniteSupport D := D.finite_support
    let F : ℤ →+ ℤ :=
      { toFun := fun x ↦ a * x
        map_zero' := by simp
        map_add' := fun x y ↦ by ring }
    change (∑ᶠ b, F (D b)) = F (∑ᶠ b, D b)
    exact (map_finsum F hs).symm

end LineCocycle

end ComplexGeometry
