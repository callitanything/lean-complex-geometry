module

public import ComplexGeometry.Algebra.Lattice.Shear.ShearGenerators
public import ComplexGeometry.Surface.Inoue.Group.IntegralPeriods

/-!
# Generating a shear lattice after an integral change of basis
-/

public section

namespace ComplexGeometry.ShearLattice

theorem le_of_unimodular (d : ShearLattice) (K : Subgroup UpperAffine)
    (N : Matrix (Fin 2) (Fin 2) ℤ) (hn : IsUnit N.det) (p : Fin 2 → ℤ)
    (hc : d.center.val ∈ K) (hg : ∀ i, (d.period (N i) (p i)).val ∈ K) :
    d.group ≤ K := by
  classical
  let H := K.subgroupOf d.group
  let φ : Additive H →+ (Fin 2 → ℤ) := (d.displacement.comp H.subtype).toAdditiveLeft
  let M : Submodule ℤ (Fin 2 → ℤ) := φ.range.toIntSubmodule
  have hrow (i : Fin 2) : N i ∈ M := by
    change N i ∈ φ.range
    refine ⟨Additive.ofMul ⟨d.period (N i) (p i), hg i⟩, ?_⟩
    change d.index (d.period (N i) (p i)) = N i
    exact d.index_period _ _
  have hroweq (i : Fin 2) : N i = ∑ j, N i j • axis j 1 := by
    funext j
    fin_cases j <;> simp [Fin.sum_univ_two, axis]
  have haxis (i : Fin 2) : axis i 1 ∈ M := by
    rw [integral_matrix_inverse N hn (fun j => N j) (fun j => axis j 1) hroweq i]
    exact M.sum_mem (fun j _ => M.smul_mem _ (hrow j))
  have htop : M = ⊤ := by
    apply top_unique
    intro l hl
    have he : axis 0 (l 0) + axis 1 (l 1) = l := by
      funext i
      fin_cases i <;> simp [axis]
    rw [← he]
    apply M.add_mem
    · have heq : axis 0 (l 0) = (l 0) • axis 0 1 := by
        funext i
        fin_cases i <;> simp [axis]
      rw [heq]
      exact M.smul_mem _ (haxis 0)
    · have heq : axis 1 (l 1) = (l 1) • axis 1 1 := by
        funext i
        fin_cases i <;> simp [axis]
      rw [heq]
      exact M.smul_mem _ (haxis 1)
  intro g hg'
  let h : d.group := ⟨g, hg'⟩
  have hl : d.index h ∈ φ.range := by
    change d.index h ∈ M
    rw [htop]
    trivial
  obtain ⟨v, hv⟩ := hl
  let w : d.group := v.toMul.val
  have hwK : w.val ∈ K := v.toMul.property
  have hwi : d.index w = d.index h := hv
  have hwform : d.period (d.index h) (d.central h) =
      w * d.center ^ (d.central h - d.central w) := by
    calc
      d.period (d.index h) (d.central h) = d.period (d.index w) (d.central h) := by rw [hwi]
      _ = d.period (d.index w) (d.central w) *
          d.period 0 (d.central h - d.central w) := by rw [d.mul_period]; simp
      _ = w * d.center ^ (d.central h - d.central w) := by rw [d.period_index, d.center_zpow]
  have hm : (w * d.center ^ (d.central h - d.central w)).val ∈ K := by
    exact K.mul_mem hwK (K.zpow_mem hc _)
  rw [← hwform, d.period_index] at hm
  exact hm

end ComplexGeometry.ShearLattice
