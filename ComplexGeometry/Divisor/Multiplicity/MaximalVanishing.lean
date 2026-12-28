module

public import ComplexGeometry.Divisor.Residual.ResidualTensor
public import ComplexGeometry.AnalyticSet.Hypersurface.ContainedHypersurface
public import ComplexGeometry.AnalyticSet.Arc.ComponentArc
public import ComplexGeometry.Surface.Normalization.Intersection

/-!
# Maximal subdivisors of vanishing, with the full multiplicities
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections}
variable {a : K.sections} {b : K.Hom L}
variable {u : moduleCohomology A 0}
  {ν : Type*} {N : LineCocycle E M ν} {r : N.sections}

/-- A section vanishes on the first summand of a decomposition. No
nonempty part of the second can be added to it. Testing lines indexed
by points suffices, as shown by `IsMaximalVanishing.nowhere_zero`. -/
structure IsMaximalVanishing (s : L.sections) (u : moduleCohomology A 0)
    (a : K.sections) (b : K.Hom L) : Prop where
  factor : b.mapSections a = s
  vanishes : VanishesOn u a
  maximal : ∀ (J : LineCocycle E M M) (w : J.sections),
    DividesSection w b → VanishesOn u (K.tensorSections J a w) → ∀ y, w.val y ≠ 0

theorem IsMaximalVanishing.nowhere_zero (h : IsMaximalVanishing s u a b)
    (hr : DividesSection r b) (hv : VanishesOn u (K.tensorSections N a r)) :
    ∀ y, r.val y ≠ 0 := by
  let t : N.centered.sections := ⟨r.val,N.centered_sections.symm ▸ r.property⟩
  have hs : DividesSection t r := by
    refine ⟨N.centeredIso.hom,Subtype.ext (funext fun y ↦ ?_)⟩
    rw [Hom.mapSections_apply,centeredIso_apply,one_mul]
  exact h.maximal N.centered t (hs.trans hr) hv

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem zero_of_dividesSection {J : LineCocycle E M ν} {w : J.sections}
    (h : DividesSection w s) (hw : w.val x = 0) : s.val x = 0 := by
  obtain ⟨f,rfl⟩ := h
  rw [Hom.mapSections_apply,hw,mul_zero]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem dense_of_dividesSection (h : DividesSection r s)
    (hd : Dense {y | s.val y ≠ 0}) : Dense {y | r.val y ≠ 0} := by
  obtain ⟨f,hf⟩ := h
  exact (dense_nonzero_factors hf hd).1

end LineCocycle

end ComplexGeometry
