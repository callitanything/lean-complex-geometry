module

public import ComplexGeometry.Surface.Elliptic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Fibration.Canonical.CanonicalFiberFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import ComplexGeometry.Surface.Elliptic.Canonical.Evaluation

/-!
# A nonzero map from a base line to the canonical line before minimization
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open Module LineCocycle

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [Nontrivial B]
  {p : X → B} (f : IsEllipticFibration E p)

/-- The evaluation map exists before the determination of its vertical
factor. In particular the fibration need not be relatively minimal. -/
theorem exists_hom_canonical_from_base :
    ∃ A : LineCocycle ℂ B B, ∃ v : (A.pullback f.holomorphic).Hom (canonicalLine E X), v ≠ 0 := by
  obtain ⟨e,hg⟩ := f.regular_genus
  let S := p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)}
  have hS : S.Finite := f.finite_criticalValues
  have hd (b : B) (hb : b ∉ S) (x : X) (hx : p x = b) :
      Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) :=
    Classical.byContradiction fun hn ↦ hb ⟨x,hn,hx⟩
  have hc (b : B) (_ : b ∉ S) := f.connected b
  obtain ⟨A,φ,_,_,_,_,hne,_⟩ := exists_canonical_directImage_formula e f.holomorphic
    f.proper hS hd hc
    (order_one_of_genus_one f.holomorphic e hd hc (fun b hb ↦ hg b (hd b hb)))
  obtain ⟨_,b,hb',_⟩ := f.exists_regularFiber
  have hb : b ∉ S := fun ⟨x,hx,he⟩ ↦ hx (hb' x he)
  obtain ⟨x,rfl⟩ := f.surjective b
  exact ⟨A,evaluationHom f.holomorphic φ.hom,fun h ↦ hne x hb (by rw [h]; rfl)⟩

end ComplexGeometry.IsEllipticFibration
