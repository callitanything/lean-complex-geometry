module

public import AtiyahSinger.Algebra.ExteriorParity
public import ComplexGeometry.Analysis.Dolbeault.ParityComparison

@[expose] public section

noncomputable section
namespace IndexInterop

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.Bidegree.FiberHodge
open ComplexGeometry.DolbeaultSymbol

abbrev exteriorPart (n : ℕ) (i : ZMod 2) :=
  CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Euclidean n)) i

/-- Identify r copies of the external parity fiber, in one map for all covectors. -/
def exteriorColumns (n r : ℕ) (i : ZMod 2) :
    (Fin r → exteriorPart n i) ≃ₗ[ℂ] paritySpace n r i := by
  let L : (Fin r → exteriorPart n i) →ₗ[ℂ] paritySpace n r i :=
    { toFun := fun v ↦ ⟨fun j ↦ antiExterior n (v j).val,
        (paritySpace_iff_components i _).mpr (fun j ↦ ⟨(v j).val, (v j).property, rfl⟩)⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext j
        exact map_add (antiExterior n) (a j).val (b j).val
      map_smul' := by
        intro c a
        apply Subtype.ext
        funext j
        exact map_smul (antiExterior n) c (a j).val }
  apply LinearEquiv.ofBijective L
  constructor
  · intro u v h
    funext j
    exact Subtype.ext (antiExterior_injective n (congrFun (congrArg Subtype.val h) j))
  · intro v
    have hx : ∀ j, ∃ y : exteriorPart n i, antiExterior n y.val = v.val j := by
      intro j
      obtain ⟨y, hy, he⟩ := (paritySpace_iff_components i v.val).mp v.property j
      exact ⟨⟨y, hy⟩, he⟩
    choose y hy using hx
    exact ⟨y, Subtype.ext (funext hy)⟩

variable {n r : ℕ}

theorem exteriorColumns_apply (i : ZMod 2) (v : Fin r → exteriorPart n i) (j : Fin r) :
    (exteriorColumns n r i v).val j = antiExterior n (v j).val := rfl

theorem exteriorColumns_clifford (i : ZMod 2) (w : Euclidean n) (v : Fin r → exteriorPart n i) :
    (exteriorColumns n r (i + 1) (fun j ↦ AtiyahSinger.cliffordSymbolParity w i (v j))).val =
      parityOperator (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n) w)
        (exteriorColumns n r i v).val := by
  funext j
  exact antiExterior_clifford_symbol w (v j).val

/-- Read a prescribed exterior action in the coordinates of the external library. -/
theorem read_exteriorColumns (i : ZMod 2) (w : Euclidean n)
    (u : paritySpace n r i) (v : paritySpace n r (i + 1))
    (h : v.val = parityOperator (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n) w) u.val) :
    (exteriorColumns n r (i + 1)).symm v =
      fun j ↦ AtiyahSinger.cliffordSymbolParity w i ((exteriorColumns n r i).symm u j) := by
  apply (exteriorColumns n r (i + 1)).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [exteriorColumns_clifford, LinearEquiv.apply_symm_apply]
  exact h


end IndexInterop
