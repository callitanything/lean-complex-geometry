module

public import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.LineBundle.Section.Trivial
public import ComplexGeometry.LineBundle.Tensor.Adjoint
public import ComplexGeometry.LineBundle.Section.Ratio

/-!
# Building a presentation by one power of a section
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E : Type*} {M ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ} (v : L.sections)

theorem exists_powerIso_zero (u : K.sections) (hu : ∀ x, u.val x ≠ 0) :
    ∃ e : (L.power 0).Iso K, e.hom.mapSections (L.powSection v 0) = u := by
  let f : (trivial E M).Iso K := ⟨K.sectionsEquivHom u, hu⟩
  let e := L.powerZeroIso.trans f
  refine ⟨e, ?_⟩
  apply Subtype.ext
  funext x
  simp [e, f, Iso.trans_hom_apply, powerZeroIso, isoOfFactorEq, Hom.mapSections_apply,
    powSection_apply, sectionsEquivHom]

theorem exists_powerIso_succ (a : L.Hom K) (n : ℕ)
    (e : (L.power n).Iso (L.homLine K)) (he : e.hom.mapSections (L.powSection v n) = a) :
    ∃ d : (L.power (↑(n + 1 : ℕ))).Iso K,
      d.hom.mapSections (L.powSection v (n + 1)) = a.mapSections v := by
  let α : (L.power (↑(n + 1 : ℕ))).Iso (L.tensor (L.power n)) :=
    isoOfFactorEq _ _ (by
      intro x
      filter_upwards [(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy
      have hn := L.factor_ne_zero (L.mem_domain y) hy
      change L.factor (L.indexAt y) (L.indexAt x) y ^ (↑(n + 1 : ℕ) : ℤ) =
        L.factor (L.indexAt y) (L.indexAt x) y *
          L.factor (L.indexAt y) (L.indexAt x) y ^ (n : ℤ)
      rw [Nat.cast_add, Nat.cast_one, zpow_add₀ hn]
      simp only [zpow_one]
      ring)
  let β : (L.tensor (L.homLine K)).Iso K := isoOfFactorEq _ _ (by
    intro x
    filter_upwards [(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy
    have hn := L.factor_ne_zero (L.mem_domain y) hy
    simp [tensor, homLine, power, hn])
  let d := (α.trans ((Iso.refl L).tensor e)).trans β
  refine ⟨d, ?_⟩
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val he) x
  simp only [Hom.mapSections_apply, powSection_apply] at hh ⊢
  simp [d, α, β, Iso.trans_hom_apply, Iso.tensor, Iso.refl, isoOfFactorEq, pow_succ]
  rw [← hh]
  ring

end LineCocycle

end ComplexGeometry
