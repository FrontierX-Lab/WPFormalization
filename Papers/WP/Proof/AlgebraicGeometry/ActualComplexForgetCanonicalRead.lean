import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraph
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFrameSections
import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeCoefficient

/-! Reading a map from the canonical line by the section coefficient of the original frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)


namespace Omega

open Opposite WP.Geometry.ModuleHomSheaf.UnitPullback

variable {X T S : Scheme.{0}} [X.IsSeparated] {q : X ⟶ k}
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x) (r : X)
    (t : T ⟶ X)

local notation "K" => actualCanonicalModuleAtlasLine A
local notation "P" => Scheme.Modules.pullback
local notation "J" => Scheme.Modules.pullbackPushforwardAdjunction
local notation "O" => ActualRelativeCanonicalModuleFrame.originalOpen (A r)

def frame (h : ⊤ ≤ t ⁻¹ᵁ O) : (P t).obj (K) ≅ unit T := by
  let i := (O).ι
  have hr : Set.range t ⊆ Set.range i := by
    rw [show Set.range i = _ from Scheme.Opens.range_ι _]
    rintro _ ⟨x,rfl⟩
    exact h (Set.mem_univ x)
  let g := IsOpenImmersion.lift i t hr
  let e := (Scheme.Modules.restrictFunctorIsoPullback i).symm.app (K) ≪≫
    actualCanonicalModuleAtlasLine_frame A r
  exact (Scheme.Modules.pullbackCongr (IsOpenImmersion.lift_fac i t hr).symm).app (K) ≪≫
    (Scheme.Modules.pullbackComp g i).symm.app (K) ≪≫
    (P g).mapIso e ≪≫ unitPullbackIso g

def read (h : ⊤ ≤ t ⁻¹ᵁ O) (a : (P t).obj (K) ⟶ unit T) : Γ(T,⊤) :=
  unitCoefficient ((frame A r t h).inv ≫ a)

set_option maxHeartbeats 1050000 in
-- On any subopen, identify the adjoint of a map with evaluation times its readout.
theorem evaluated (h : ⊤ ≤ t ⁻¹ᵁ O) (a : (P t).obj (K) ⟶ unit T)
    {V : X.Opens} (hV : V ≤ O) (x : Γ((K),V)) :
    ((J t).homEquiv _ _ a).app V x =
      t.app V (actualCanonicalModuleAtlasLine_sectionFrame A hV x) *
        T.presheaf.map (homOfLE le_top).op (read A r t h a) := by
  let i := (O).ι
  have hr : Set.range t ⊆ Set.range i := by
    rw [show Set.range i = _ from Scheme.Opens.range_ι _]
    rintro _ ⟨x,rfl⟩
    exact h (Set.mem_univ x)
  let g := IsOpenImmersion.lift i t hr
  let u := (actualCanonicalModuleAtlasLine_frame A r).hom
  let c := actualCanonicalModuleAtlasLine_sectionFrame A hV x
  have hc : u.app (i ⁻¹ᵁ V) ((K).presheaf.map (homOfLE (i.image_preimage_le V)).op x) =
      i.app V c := by
    rw [show u = (actualCanonicalModuleAtlasLine_frame A r).hom from rfl,
      actualCanonicalModuleAtlasLine_frame_app A r,Scheme.Opens.ι_app]
    exact actualCanonicalModuleAtlasLine_sectionFrame_restrict A hV (i.image_preimage_le V) x
  let E := frame A r t h
  let z := E.inv ≫ a
  have H := actualOpenFrame_pullback_adjoint_app i g
    (IsOpenImmersion.lift_fac i t hr).symm u z V x c hc
  change ((J t).homEquiv _ _ (E.hom ≫ z)).app V x = z.app (t ⁻¹ᵁ V) (t.app V c) at H
  rw [unitMapValue,show E.hom ≫ z = a from E.hom_inv_id_assoc a] at H
  exact H

end Omega

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
