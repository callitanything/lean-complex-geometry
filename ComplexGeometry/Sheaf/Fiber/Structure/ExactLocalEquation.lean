module

public import Oka.AbSections
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import ComplexGeometry.Sheaf.Fiber.Evaluation.EvaluationDivision

/-!
# Transporting the quotient sequence to a single local equation
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

variable {X : TopCat.{0}} {T : ShortComplex (AbSheaf X)} (hT : T.ShortExact)
  {F : AbSheaf X} (f : F ⟶ F) (q : F ⟶ T.X₃) (i : F ≅ T.X₁) (j : F ≅ T.X₂)

include hT in
theorem shortExact_localEquation
    (hf : f ≫ j.hom = i.hom ≫ T.f) (hq : j.hom ≫ T.g = q) :
    ∃ hz : f ≫ q = 0, (ShortComplex.mk f q hz).ShortExact := by
  have hz : f ≫ q = 0 := by
    rw [← hq, ← Category.assoc, hf, Category.assoc, T.zero]
    simp
  let A := ShortComplex.mk f q hz
  have e : A ≅ T := ShortComplex.isoMk i j (Iso.refl _) (by simpa using hf.symm)
    (by simpa using hq)
  exact ⟨hz, ShortComplex.shortExact_of_iso e.symm hT⟩

end DirectImage

end ComplexGeometry
