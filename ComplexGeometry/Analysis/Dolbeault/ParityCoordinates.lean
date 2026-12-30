module

public import ComplexGeometry.Analysis.Dolbeault.ProductCore
public import ComplexGeometry.Analysis.Dolbeault.SymbolParity
public import ComplexGeometry.Analysis.FrechetHodge.EvenOdd

/-!
# Finite product coordinates for parity forms

The equivalence includes zero-dimensional and zero-rank cases.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe
open ComplexGeometry.FrechetOperator ComplexGeometry.DolCoordinates
open ComplexGeometry.DolbeaultSymbol
open scoped Classical

namespace ComplexGeometry.DolParityCoordinates

variable {n r b : ℕ}

abbrev degree (b : ℕ) (i : Fin (n+1)) : ℕ := evenDegree i + b
abbrev Model (n r b : ℕ) := ProductModel (n := n) (r := r) (I := Fin (n+1)) 0 (degree b)

/-- Each matrix unit in the coordinate space has the required bidegree. -/
theorem unit_typed {q : ℕ} (i : Slot n r 0 q) (j : Fin r) :
    ofType 0 q (unit i j) := by
  classical
  by_cases h : j = i.1
  · subst j
    simpa [unit] using basis_type i.2.1 i.2.2
  · simp [unit, h, type_zero]

/-- Reconstruction by `vector` preserves the fixed bidegree. -/
theorem vector_typed {q : ℕ} (u : Slot n r 0 q → ℂ) (j : Fin r) :
    ofType 0 q (vector u j) := by
  classical
  simp only [vector, Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_induction
  · intro a b ha hb
    exact type_add ha hb
  · exact type_zero
  · intro i hi
    exact type_smul _ (unit_typed i j)

/-- A coordinate of a different antiholomorphic degree vanishes.
This uses the existing general `outside_degree` lemma, whose proof uses
uniqueness of the bidegree of the exterior basis code. -/
theorem coord_other_degree {q q' : ℕ} (hne : q ≠ q')
    (i : Slot n r 0 q) {v : Fin r → Alg n}
    (hv : ∀ j, ofType 0 q' (v j)) : coord i v = 0 := by
  have hpair : (0,q) ≠ (0,q') := by
    intro h
    exact hne (Prod.mk.inj h).2
  have hc := LinearMap.mem_ker.mp (outside_degree hpair i.2.1 i.2.2 (hv i.1))
  rw [readCoeff_apply, smul_eq_mul, mul_one] at hc
  exact hc

/-- Coordinates in a different degree vanish on a reconstructed vector. -/
theorem coord_vector_other {q q' : ℕ} (hne : q ≠ q')
    (i : Slot n r 0 q) (u : Slot n r 0 q' → ℂ) :
    coord i (vector u) = 0 :=
  coord_other_degree hne i (vector_typed u)

/-- `vector` as a linear map for one degree. -/
def vectorLinear (q : ℕ) : (Slot n r 0 q → ℂ) →ₗ[ℂ] (Fin r → Alg n) where
  toFun := vector
  map_add' u v := by
    classical
    simp [vector, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    classical
    simp [vector, smul_smul, Finset.smul_sum]

/-- Sum the reconstructed homogeneous pieces. -/
def sumVector : Model n r b →ₗ[ℂ] (Fin r → Alg n) :=
  ∑ i : Fin (n+1), (vectorLinear (n := n) (r := r) (degree b i)).comp (LinearMap.proj i)

/-- Each parity coordinate vector maps to the span of that parity. -/
theorem sumVector_mem (hb : b < 2) (u : Model n r b) :
    sumVector u ∈ parityNat n r b := by
  classical
  simp only [sumVector, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.subset_span
  refine ⟨degree b i, ?_, vector_typed (u i)⟩
  rw [degree, evenDegree_eq]
  omega

/-- The reconstruction map with codomain restricted to the parity space. -/
def reconstruct (hb : b < 2) : Model n r b →ₗ[ℂ] parityNat n r b :=
  (sumVector (n := n) (r := r) (b := b)).codRestrict _ (sumVector_mem hb)

/-- Read each homogeneous degree from a parity vector. -/
def coordinates : parityNat n r b →ₗ[ℂ] Model n r b :=
  LinearMap.pi fun _i ↦ LinearMap.pi fun j ↦ (coord j).comp (parityNat n r b).subtype

/-- Reading a reconstructed product recovers each coordinate. -/
theorem coordinates_reconstruct (hb : b < 2) (u : Model n r b) :
    coordinates (reconstruct hb u) = u := by
  classical
  funext i j
  change coord j (sumVector u) = u i j
  simp only [sumVector, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
  rw [Finset.sum_eq_single i]
  · exact coord_vector (u i) j
  · intro k hk hki
    have hdeg : degree b i ≠ degree b k := by
      intro he
      apply hki
      apply Fin.ext
      simp only [degree, evenDegree_eq] at he
      omega
    exact coord_vector_other hdeg j (u k)
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Every nonzero homogeneous generator of parity b occurs among the finite
product degrees. Excess-degree generators are identically zero. -/
theorem generator_reconstruct (hb : b < 2) {q : ℕ} (hq : q % 2 = b)
    (v : Fin r → Alg n) (hv : ∀ j, ofType 0 q (v j)) :
    ∑ i : Fin (n+1), vector (fun j : Slot n r 0 (degree b i) ↦ coord j v) = v := by
  by_cases htop : q ≤ n
  · let i : Fin (n+1) := ⟨q / 2, by omega⟩
    have hd : degree b i = q := by
      simp only [degree, evenDegree_eq, i]
      omega
    rw [Finset.sum_eq_single i]
    · apply HolBundle.Presentation.Hodge.DisplayProbe.expand
      intro j
      rw [hd]
      exact hv j
    · intro k hk hki
      have hdeg : degree b k ≠ q := by
        intro he
        apply hki
        apply Fin.ext
        have heq : degree b k = degree b i := he.trans hd.symm
        simp only [degree, evenDegree_eq] at heq
        omega
      have hz : (fun j : Slot n r 0 (degree b k) ↦ coord j v) = 0 := by
        funext j
        exact coord_other_degree hdeg j hv
      rw [hz]
      simp [vector]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · have hv0 : v = 0 := by
      funext j
      exact excess (hv j) (by omega)
    subst v
    simp [vector, unit]

/-- A parity vector is the sum of its finite homogeneous coordinate pieces. -/
theorem reconstruct_coordinates (hb : b < 2) (v : parityNat n r b) :
    reconstruct hb (coordinates v) = v := by
  apply Subtype.ext
  let C : (Fin r → Alg n) →ₗ[ℂ] Model n r b :=
    LinearMap.pi fun _i ↦ LinearMap.pi fun j ↦ coord j
  let D : (Fin r → Alg n) →ₗ[ℂ] (Fin r → Alg n) :=
    sumVector.comp C - LinearMap.id
  have hspan : parityNat n r b ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro v ⟨q,hq,hv⟩
    change v ∈ D.ker
    rw [LinearMap.mem_ker]
    change sumVector (C v) - v = 0
    apply sub_eq_zero.mpr
    simp only [sumVector, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    change (∑ i : Fin (n+1), vector (fun j : Slot n r 0 (degree b i) ↦ coord j v)) = v
    exact generator_reconstruct hb hq v hv
  have he := LinearMap.mem_ker.mp (hspan v.property)
  change sumVector (C v.val) - v.val = 0 at he
  change sumVector (C v.val) = v.val
  exact sub_eq_zero.mp he

/-- The finite product model is the even or odd coefficient space. -/
def parityCoordinates (hb : b < 2) : Model n r b ≃ₗ[ℂ] parityNat n r b where
  toFun := reconstruct hb
  invFun := coordinates
  left_inv := coordinates_reconstruct hb
  right_inv := reconstruct_coordinates hb
  map_add' := map_add (reconstruct hb)
  map_smul' := map_smul (reconstruct hb)

/-- The forward map is the sum of the `vector` reconstructions. -/
theorem parityCoordinates_apply (hb : b < 2) (u : Model n r b) :
    (parityCoordinates hb u).val = ∑ i : Fin (n+1), vector (u i) := by
  change sumVector u = _
  simp only [sumVector, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rfl

/-- Change coframe independently in every coefficient column. -/
def backColumns (B : OneOne.Mat n) : (Fin r → Alg n) →ₗ[ℂ] (Fin r → Alg n) :=
  LinearMap.pi fun j ↦ (back B).toLinearMap.comp (LinearMap.proj j)

/-- A change of coframe preserves each parity span. -/
theorem backColumns_mem (B : OneOne.Mat n) {v : Fin r → Alg n}
    (hv : v ∈ parityNat n r b) : backColumns B v ∈ parityNat n r b := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨q,hq,ht⟩ := hv
      apply Submodule.subset_span
      refine ⟨q,hq,?_⟩
      intro j
      exact back_type B (ht j)
  | zero => simp
  | add x y hx hy ihx ihy => simpa using Submodule.add_mem _ ihx ihy
  | smul c x hx ih => simpa using Submodule.smul_mem _ c ih

/-- A unit coframe change acts invertibly on the parity space. -/
def parityBack (B : OneOne.Mat n) (hB : IsUnit B) : parityNat n r b ≃ₗ[ℂ] parityNat n r b where
  toFun v := ⟨backColumns B v, backColumns_mem B v.property⟩
  invFun v := ⟨backColumns B⁻¹ v, backColumns_mem B⁻¹ v.property⟩
  left_inv v := by
    apply Subtype.ext
    funext j
    change back B⁻¹ (back B (v.val j)) = v.val j
    rw [back_mul, Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hB), back_one]
  right_inv v := by
    apply Subtype.ext
    funext j
    change back B (back B⁻¹ (v.val j)) = v.val j
    rw [back_mul, Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det _).mp hB), back_one]
  map_add' v w := Subtype.ext (map_add (backColumns B) v.val w.val)
  map_smul' c v := Subtype.ext (map_smul (backColumns B) c v.val)

/-- Compose a normal coframe change with the product-to-parity identification. -/
def normalParityCoordinates (hb : b < 2) (G B : OneOne.Mat n)
    (e : OneOne.pull G B = 1) : Model n r b ≃ₗ[ℂ] parityNat n r b :=
  (parityCoordinates hb).trans (parityBack B (OneOne.isUnit_of_pull_one e))

end ComplexGeometry.DolParityCoordinates
