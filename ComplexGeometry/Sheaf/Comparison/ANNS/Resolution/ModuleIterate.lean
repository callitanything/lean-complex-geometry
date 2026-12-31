module

public import ComplexGeometry.Sheaf.Cohomology.Connecting.Iterate
public import ComplexGeometry.Sheaf.Comparison.ANNS.Resolution.IteratedBoundary
public import ANNS.ChapterII.UnderlyingComparison

/-!
# Iterated connecting maps in the cohomology of modules

The iterated connecting maps of a resolution by modules over another sheaf of rings
agree with `moduleIterate` after passing to additive sheaves, along maps of the
short exact sequences.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Manifold ContDiff
open ANNS.ChapterII ANNS.ChapterII.ResolutionCycles

namespace ComplexGeometry.ResolutionBoundary

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {Z Y : ℕ → SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  {f : ∀ i, Z i ⟶ Y i} {g : ∀ i, Y i ⟶ Z (i + 1)} {w : ∀ i, f i ≫ g i = 0}

variable (hS : ∀ i, (ShortComplex.mk (f i) (g i) (w i)).ShortExact)

variable {R : Sheaf (Opens.grothendieckTopology ↑(TopCat.of M)) RingCat.{0}}
  {K : CochainComplex (SheafOfModules.{0} R) ℕ} (he : ∀ i, K.ExactAt (i + 1))

attribute [local instance] ANNS.ChapterII.sections_additive

variable (R) in
/-- Global sections of modules over a sheaf of rings on `M`. -/
abbrev globalSections : SheafOfModules.{0} R ⥤ ModuleCat.{0} (R.obj.obj (op (⊤ : Opens (TopCat.of M)))) :=
  SheafOfModules.evaluation.{0} R (op (⊤ : Opens (TopCat.of M)))

instance additive_globalSections : (globalSections R).Additive :=
  ANNS.ChapterII.sections_additive (X := TopCat.of M) R ⊤

/-- The iterated connecting maps of a resolution, read in the cohomology of the
modules `Z i` along maps `a i` from the sheaves of cycles. -/
theorem compare_iterate_module
    (a : ∀ i, (Underlying.forgetAb R).obj (K.cycles i) ⟶ additiveSheaf (Z i))
    (b : ∀ i, (Underlying.forgetAb R).obj (K.X i) ⟶ additiveSheaf (Y i))
    (h₁ : ∀ i, (Underlying.forgetAb R).map (K.iCycles i) ≫ b i = a i ≫ additiveSheafMap (f i))
    (h₂ : ∀ i, (Underlying.forgetAb R).map (K.toCycles i (i + 1)) ≫ a (i + 1) =
      b i ≫ additiveSheafMap (g i)) (n : ℕ) :
    ∀ (i j : ℕ) (h : i + n = j) (z : (globalSections R).obj (K.cycles j)),
      Sheaf.H.map (a i) n (Underlying.compare (K.cycles i) n
        (iterate (globalSections R) he n i j h z)) =
          moduleIterate hS n i j h (Sheaf.H.map (a j) 0 (Underlying.compare (K.cycles j) 0
            (iterate (globalSections R) he 0 j j rfl z))) := by
  induction n with
  | zero =>
    intro i j h z
    subst h
    rfl
  | succ n ih =>
    intro i j h z
    let φ : ((row K i).map (SheafOfModules.toSheaf R)) ⟶
        ((ShortComplex.mk (f i) (g i) (w i)).map (SheafOfModules.toSheaf _)) :=
      { τ₁ := a i, τ₂ := b i, τ₃ := a (i + 1), comm₁₂ := (h₁ i).symm, comm₂₃ := (h₂ i).symm }
    let x := iterate (globalSections R) he n (i + 1) j (by omega) z
    have hc := Underlying.compare_δ (row_shortExact K i (he i)) n x
    have hn := Sheaf.H.δ_naturality n (n + 1) rfl
      (Underlying.forgetExact (row_shortExact K i (he i))) (Oka.Grauert.under_exact (hS i)) φ
      (Underlying.compare (K.cycles (i + 1)) n x)
    refine (congrArg (Sheaf.H.map (a i) (n + 1)) hc).trans (hn.symm.trans ?_)
    exact congrArg (moduleCohomologyδ (hS i) n) (ih (i + 1) j (by omega) z)

end ComplexGeometry.ResolutionBoundary
