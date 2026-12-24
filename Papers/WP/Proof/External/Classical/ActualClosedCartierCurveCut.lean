import Papers.WP.Proof.External.Classical.ActualLineHomDirectImage
import Papers.WP.Proof.External.Classical.ActualMixedGridOriginSequences
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealLocalEquations

/-!
# Restricting a line to a Cartier cut on the curve

The kernel of the pushed restriction is the actual pushed ideal.
After comparing a local regular equation with its pullback, the
quotient is the structure module of the original finite scheme.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts

open CategoryTheory.Limits WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

variable {Y X : Scheme.{0}} (a : Y ⟶ X)

local notation "G" => Scheme.Modules.pushforward a
local notation "F" => Scheme.Modules.pullback a

/-- The actual ideal sequence of a closed subscheme stays exact when
pushed along an affine morphism, in particular a closed immersion. -/
theorem push_closed_cut_sequence [IsAffineHom a] {Z : Scheme.{0}}
    (u : Z ⟶ Y) [IsClosedImmersion u] :
    RestrictionSequence ((G).obj (ideal u)) (cutModule a) (cutModule (u ≫ a)) := by
  let r := WP.Geometry.SectionConormal.evaluation u
  let g := (G).map r
  have e : Epi g := by
    let T := SheafOfModules.toSheaf X.ringCatSheaf
    apply Functor.epi_of_epi_map T
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi (T.map g)).mp
    apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
    intro V t x hx
    obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset (U := V) (x := x) hx
    exact ⟨W, hWV, u.app_surjective (a ⁻¹ᵁ W) (hW.preimage a) _, hxW⟩
  let _ : PreservesLimitsOfSize.{0, 0} (G) :=
    (Scheme.Modules.pullbackPushforwardAdjunction a).rightAdjoint_preservesLimits
  let d := asIso (kernelComparison r (G))
  let c := (Scheme.Modules.pushforwardComp u a).app (unit Z)
  have h : RestrictionSequence (kernel g) (cutModule a) ((G).obj (cutModule u)) :=
    ⟨kernel.ι g, g, kernel.condition g, { exact := ShortComplex.exact_kernel g }⟩
  exact h.transport d (Iso.refl _) c.symm

variable (L : X.Modules) {ι : Type} (O : ι → X.Opens) (hO : iSup O = ⊤)
    (e : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

/-- The sheaf of maps to the closed structure module is the direct
image of the pulled-back line dual. -/
def homCutModuleIso (h : iSup O = ⊤) :
    homSheaf X L (cutModule a) ≅ (G).obj ((F).obj (lineDual L)) := by
  let : IsIso (comparison a L (unit X)) :=
    comparison_isIso_of_unit_frames X L (unit X) a O h e
  exact homDirectImageIso a L (unit Y) O h e ≪≫ (G).mapIso
    (homIso Y (Iso.refl _) (unitPullbackIso a).symm ≪≫ (asIso (comparison a L (unit X))).symm)

/-- Regular principal equations for an actual closed ideal. -/
def CartierEquations {S Z : Scheme.{0}} (v : Z ⟶ S) : Prop :=
  ∀ x : S, ∃ (U : S.affineOpens) (r : Γ(S, U.val)),
    x ∈ U.val ∧ v.ker.ideal U = Ideal.span {r} ∧ r ∈ nonZeroDivisorsRight Γ(S, U.val)

variable {K : Type} [Field K] {q : X ⟶ Spec (CommRingCat.of K)}

include hO e in
/-- A true Cartier intersection with the curve gives its initial
point sequence. All three point directions use this same assertion. -/
theorem closed_cartier_point_sequence [IsClosedImmersion a]
    {D : Scheme.{0}} (v : D ⟶ X) [IsClosedImmersion v] (hv : CartierEquations v)
    (hl : lineDual L ≅ ideal v)
    (C : SurfacePointCut q) (u : C.terminal ⟶ Y) [IsClosedImmersion u]
    (hu : CartierEquations u) (w : C.terminal ⟶ D)
    (he : u ≫ a = C.i) (hw : u ≫ a = w ≫ v) (hk : u.ker = v.ker.comap a) :
    RestrictionSequence (homSheaf X L (cutModule a)) (cutModule a) (pointSheaf C) := by
  let : IsIso (beta v u a w hw) :=
    cartierBeta_isIso_of_regular_local_equations v u a w hw hk hv hu
  let p := homCutModuleIso a L O e hO ≪≫
    (G).mapIso ((F).mapIso hl ≪≫ asIso (beta v u a w hw))
  let c : cutModule (u ≫ a) ≅ pointSheaf C :=
    eqToIso (congrArg (fun k : C.terminal ⟶ X => cutModule k) he)
  exact (push_closed_cut_sequence a u).transport p (Iso.refl _) c.symm

end WP.NefFoundations.NativeCuts
