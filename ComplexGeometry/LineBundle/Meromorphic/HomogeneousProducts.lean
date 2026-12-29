module

public import ComplexGeometry.LineBundle.Meromorphic.GermProducts
public import ComplexGeometry.LineBundle.Section.Ratio

/-!
# Homogeneous products in a fixed tensor power
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open holomorphicGerms

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable {I : Type*} [Fintype I] {D : ℕ} (s : I → L.sections) (u : I → ℕ)
  (hu : ∑ i, u i = D)

include hu in
theorem coeff_homogeneousProduct (j : ι) (x : M) :
    (L.power D).coeff (fun y ↦ ∏ i, (s i).val y ^ u i) j x =
      ∏ i, L.coeff (s i).val j x ^ u i := by
  simp [coeff, power, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hu]

/-- Every exponent vector of weight D gives a section of the same tensor power. -/
def homogeneousProduct (hu : ∑ i, u i = D) : (L.power D).sections :=
  ⟨fun x ↦ ∏ i, (s i).val x ^ u i, by
    apply (L.power D).mem_sections_iff.mpr
    intro j x hx
    have he : (L.power D).coeff (fun y ↦ ∏ i, (s i).val y ^ u i) j =
        fun y ↦ ∏ i, L.coeff (s i).val j y ^ u i :=
      funext (coeff_homogeneousProduct s u hu j)
    rw [he]
    apply ContMDiffWithinAt.prod
    intro i _
    exact (L.mem_sections_iff.mp (s i).property j x hx).pow _⟩

theorem sectionGerm_homogeneousProduct (x : M) :
    sectionGerm (homogeneousProduct s u hu) x = ∏ i, sectionGerm (s i) x ^ u i :=
  sectionGerm_eq_product (fun _ ↦ L) s u _ x
    (coeff_homogeneousProduct s u hu (L.indexAt x))

theorem dense_powSection {t : L.sections} (ht : Dense {x | t.val x ≠ 0}) (D : ℕ) :
    Dense {x | (L.powSection t D).val x ≠ 0} :=
  ht.mono (fun _ hx ↦ pow_ne_zero _ hx)

end ComplexGeometry.LineCocycle
