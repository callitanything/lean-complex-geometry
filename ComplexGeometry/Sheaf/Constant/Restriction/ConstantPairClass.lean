module

public import ANNS.ChapterII.CechBaseSingular

/-!
# Pairs of classes with locally constant coefficients
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

variable {X : TopCat.{0}} {P Q : Type} [AddCommGroup P] [AddCommGroup Q]

/-- Assemble two constant coefficient classes without choosing a common cover. -/
def constantPairClass {n : ℕ} (x : Hs (GX X P) n) (y : Hs (GX X Q) n) :
    Hs (GX X (P × Q)) n :=
  Sheaf.H.map (coefficient X (LinearMap.inl ℤ P Q)) n x +
    Sheaf.H.map (coefficient X (LinearMap.inr ℤ P Q)) n y

theorem constantPairClass_fst {n : ℕ} (x : Hs (GX X P) n) (y : Hs (GX X Q) n) :
    Sheaf.H.map (coefficient X (LinearMap.fst ℤ P Q)) n (constantPairClass x y) = x := by
  have h₁ : coefficient X (LinearMap.inl ℤ P Q) ≫ coefficient X (LinearMap.fst ℤ P Q) = 𝟙 _ := by
    ext U s
    apply Subtype.ext
    funext z
    rfl
  have h₂ : coefficient X (LinearMap.inr ℤ P Q) ≫ coefficient X (LinearMap.fst ℤ P Q) = 0 := by
    ext U s
    apply Subtype.ext
    funext z
    rfl
  simp only [constantPairClass, map_add, ← Sheaf.H.map_comp_apply, h₁, h₂,
    Sheaf.H.map_id_apply]
  simp [Sheaf.H.map_apply]

theorem constantPairClass_snd {n : ℕ} (x : Hs (GX X P) n) (y : Hs (GX X Q) n) :
    Sheaf.H.map (coefficient X (LinearMap.snd ℤ P Q)) n (constantPairClass x y) = y := by
  have h₁ : coefficient X (LinearMap.inl ℤ P Q) ≫ coefficient X (LinearMap.snd ℤ P Q) = 0 := by
    ext U s
    apply Subtype.ext
    funext z
    rfl
  have h₂ : coefficient X (LinearMap.inr ℤ P Q) ≫ coefficient X (LinearMap.snd ℤ P Q) = 𝟙 _ := by
    ext U s
    apply Subtype.ext
    funext z
    rfl
  simp only [constantPairClass, map_add, ← Sheaf.H.map_comp_apply, h₁, h₂,
    Sheaf.H.map_id_apply]
  simp [Sheaf.H.map_apply]

end ComplexGeometry
