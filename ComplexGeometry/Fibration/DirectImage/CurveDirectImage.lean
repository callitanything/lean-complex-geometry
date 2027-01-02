module

public import ComplexGeometry.Curve.LinearSeries.Pullback
public import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.LineBundle.Pullback.PullbackOpen

/-!
# Direct image of lines from the base curve

The isomorphism acts by ordinary pullback on each open.
-/

public noncomputable section

open CategoryTheory Function Opposite Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}

variable (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {ι : Type*} (L : LineCocycle ℂ B ι)

variable (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))

/-- For a proper open holomorphic surjection to a curve with preconnected regular fibers,
pullback over an open is an equivalence linear over the holomorphic functions on that open.
The source and base are in `Type` as required by the module-sheaf construction. -/
@[expose] def curvePullbackEquivOn (U : Opens B) :
    L.moduleSheaf.val.obj (op U) ≃ₗ[(holomorphicStructureSheaf ℂ B).obj.obj (op U)]
      ((holomorphicPushforward hp).obj (L.pullback hp).moduleSheaf).val.obj (op U) :=
  LinearEquiv.ofBijective
    (show L.moduleSheaf.val.obj (op U) →ₗ[(holomorphicStructureSheaf ℂ B).obj.obj (op U)]
        ((holomorphicPushforward hp).obj (L.pullback hp).moduleSheaf).val.obj (op U) from
      { toFun := fun s ↦ L.pullbackOn hp U s
        map_add' := by
          intro a b
          exact (L.pullbackOn hp U).map_add a b
        map_smul' := by
          intro r a
          apply Subtype.ext
          rfl
      })
    (by exact L.bijective_pullbackOn_curve hp ho hs hpr hconn U)

/-- For a proper open holomorphic surjection to a curve with preconnected regular fibers, the
equivalence acts by the original pullback of sections in the chosen frames. -/
theorem curvePullbackEquivOn_apply (U : Opens B) (s : L.sectionsOn U) :
    L.curvePullbackEquivOn hp ho hs hpr hconn U s = L.pullbackOn hp U s := rfl

/-- For a proper open holomorphic surjection to a curve with preconnected regular fibers, the
line is the direct image of its pullback. Source and base are in `Type` as for module sheaves. -/
@[expose] def curvePullbackDirectImageIso :
    L.moduleSheaf ≅ (holomorphicPushforward hp).obj (L.pullback hp).moduleSheaf :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun U ↦ (L.curvePullbackEquivOn hp ho hs hpr hconn (unop U)).toModuleIso) (by
        intro U V i
        ext s
        rfl
      ))

/-- For a proper open holomorphic surjection to a curve with preconnected regular fibers, the
direct-image comparison acts by the original pullback on every open. -/
theorem curvePullbackDirectImageIso_hom_app (U : Opens B) (s : L.sectionsOn U) :
    (L.curvePullbackDirectImageIso hp ho hs hpr hconn).hom.val.app (op U) s =
      L.pullbackOn hp U s := by
  change (((SheafOfModules.forget _).map
    (L.curvePullbackDirectImageIso hp ho hs hpr hconn).hom).app (op U) s) = _
  simp only [curvePullbackDirectImageIso, Functor.preimageIso_hom, Functor.map_preimage]
  rfl

end ComplexGeometry.LineCocycle
