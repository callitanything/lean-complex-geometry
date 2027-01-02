module

public import ComplexGeometry.Sheaf.Fiber.Structure.InverseFiberScalar
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicAtlas
import ComplexGeometry.Sheaf.InverseImage.Along.LocalAlongExt
public import ComplexGeometry.Sheaf.Fiber.Evaluation.LocalFiberValue

/-!
# A constant scalar on the inverse image along a fiber
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold
open Oka Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert

namespace ComplexGeometry

open DirectImage LineCocycle

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  {D : Opens B} (hb : b ∈ D)

omit [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] in
set_option backward.isDefEq.respectTransparency false in
theorem inverseFiberScalar_constant (c : ℂ) :
    inverseFiberScalar (holomorphicFunctionsMap hp).ringMap
        (M := (SheafOfModules.unit (holomorphicStructureSheaf E M))) b hb (⟨fun _ ↦ c, contMDiff_const⟩ : HolomorphicFunction ℂ D) =
      (BaseMap.inv (Trace.incl (X := TopCat.of M) (p ⁻¹' {b}))).map
        (additiveSheafMap (scalarEnd (SheafOfModules.unit (holomorphicStructureSheaf E M)) c)) := by
  let i := Trace.incl (X := TopCat.of M) (p ⁻¹' {b})
  let W := Opens.comap (⟨p, hp.continuous⟩ : C(M, B)) D
  let h : ⊤ ≤ BaseMap.pre i W := top_le_tube ⟨p, hp.continuous⟩ i (b := b)
    (fun z ↦ z.property) hb
  let A := SheafOfModules.unit (holomorphicStructureSheaf E M)
  let r := pull (holomorphicFunctionsMap hp).ringMap D
    (⟨fun _ ↦ c, contMDiff_const⟩ : HolomorphicFunction ℂ D)
  let k := additiveSheafMap (scalarEnd A c)
  change localScalarAlong i h r A = (BaseMap.inv i).map k
  apply local_along_ext i h
  intro V v s
  rw [localScalarAlong_apply i h r A V v s]
  have hn := BaseMap.sec_square i (BaseMap.unit i (under A))
    (BaseMap.unit i (under A)) k ((BaseMap.inv i).map k)
    ((BaseMap.adj i).unit.naturality k) V s
  apply Eq.trans _ hn
  congr 1

end ComplexGeometry
