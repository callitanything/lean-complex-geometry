module

public import ComplexGeometry.Divisor.Residual.ResidualCoefficient

/-!
# Residual values in fixed frames
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections}
variable {a : K.sections} {b : K.Hom L}
variable {u : moduleCohomology A 0}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem zero_of_residual (he : b.mapSections a = s) (hb : b.val x = 0) :
    s.val x = 0 := by rw [← he,Hom.mapSections_apply,hb,zero_mul]

namespace VanishesOn

variable (h : VanishesOn u a) (F : DivisorFrames s A)
  (he : b.mapSections a = s) (hd : Dense {y | s.val y ≠ 0})

include he hd in
theorem eval_division (i : M) (hx : s.val x = 0) (hb : b.val x = 0)
    {v : moduleStalk A x} (hv : cohomologyZeroGerm A x u = sectionGerm a x • v) :
    (F.generator i x).eval hx (h.division x) = (F.generator i x).eval hx v :=
  (F.generator i x).residual_eval he hd hx hb ((h.smul_division x).trans hv)

include he hd in
theorem eval_division_coeff (x : M) :
    ∃ (g : M → ℂ) (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x),
      (∃ c : holomorphicGerms E x, cohomologyZeroGerm A x u =
        sectionGerm a x • ((c * ofFun hg) • F.frame x x)) ∧
      ∀ᶠ y in 𝓝 x, ∀ hb : b.val y = 0,
        (F.generator x y).eval (zero_of_residual he hb) (h.division y) =
          K.factor (K.indexAt y) (K.indexAt x) y * g y := by
  obtain ⟨g,hg⟩ := h.exists_residual_coeff F x
  obtain ⟨hgx,c,_,hc⟩ := hg.self_of_nhds
  refine ⟨g,hgx,⟨c,hc⟩,?_⟩
  filter_upwards [hg] with y hy hb
  obtain ⟨hy,c,hc,hv⟩ := hy
  rw [h.eval_division F he hd x _ hb hv,IsDivisorGenerator.eval_smul_self,
    map_mul,hc,value_ofFun]

end VanishesOn

end LineCocycle

end ComplexGeometry
