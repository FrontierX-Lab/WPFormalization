import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberClosedLiftRetwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedRetwistNativeSides
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsNamedAxisRetwist

/-! The independent phase isotope on an actual native pants chamber can
use the literal placed frames of its original graph half-edges. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Local.CutTree GraphSeam
open WP.V5.Local.CutNielsen WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.OriginalBD Axial

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
  (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (cut : Fin r → PSLAxis Γ)
  (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
  (hAxis : ∀ e, range (cut e).axis = F.placedAxis q (e,1))
  (C : Fin D.components → Vertex Γ cut)
  (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
  (hGroup : ∀ i, Deck (componentSurface Γ cut (C i)) = (F.nativeAlgebra q).group i)

local notation "κ" => prescribedNativeTuple Γ l cut
local notation "K" => orderedCut l.group κ
local notation "Sides[" i "]" => {s : Fin r × Fin 2 // D.edgeVertex s = i}
local notation "U[" z "]" => pieceDomain l.group K z
local notation "L[" z "]" => pieceGroup l.group K z
local notation "T[" s ";" a "]" => (q (D.edgeVertex s) • conjugateAxis (F.frame s.1 s.2) a)

include hDeck hAxis hCh hGroup in
/-- The isotopy of an actual original bordered chamber gives any real
prescribed movement on each of its named placed graph half-axes. -/
theorem original_prescribed_native_chamber_retwist
    (hi : Function.Injective κ)
    (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
      (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ e f, e ≠ f → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ f)))
    (c : Fin D.components) (z : ℍ) (hz : z ∈ componentRegion Γ cut (C c)) :
    ∃ V : Set U[z], IsOpen V ∧ V.Nonempty ∧
      ∀ u : Sides[c] → ℝ, ∃ H : unitInterval → U[z] ≃ₜ U[z],
        Continuous (fun b : unitInterval × U[z] => H b.1 b.2) ∧
        (∀ x, H 0 x = x) ∧ (∀ b x, x ∈ V → H b x = x) ∧
        (∀ (b : unitInterval) (a : L[z]) (x : U[z]),
          H b ⟨(a : SL(2,ℝ)) • x.val,pieceDomain_invariant l.group K z a _ x.property⟩ =
            ⟨(a : SL(2,ℝ)) • (H b x).val,pieceDomain_invariant l.group K z a _ (H b x).property⟩) ∧
        ∀ (b : unitInterval) (s : Sides[c]) (a : ℝ) (p : U[z]), p.val = T[s.val;a] →
          (H b p).val = T[s.val;(a + b.val * u s)] := by
  let hzK : z ∈ FiniteCut.cutOpen l.group K := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz.1
  obtain ⟨ι,hι,hAxis⟩ := F.original_prescribed_native_side_lifts q Γ l cut hDeck hAxis C hCh hGroup
    hi hs hd c z hz
  let α (s : Sides[c]) (a : ℝ) : U[z] :=
    ⟨T[s.val;a],(pieceDomain_closed l.group K z).frontier_subset ((ι s).property (by
      rw [hAxis]
      exact ⟨_,mem_range_self a,rfl⟩))⟩
  have hI (s : Sides[c]) : Isometry (α s) :=
    (isometry_smul ℍ (q (D.edgeVertex s.val))).comp (isometry_conjugateAxis (F.frame s.val.1 s.val.2))
  have hR (s : Sides[c]) : range (α s) = range (namedPantsPhysicalAxis l.group K z (ι s)) := by
    apply Subtype.val_injective.image_injective
    rw [← range_comp,← range_comp]
    change range (fun a : ℝ => T[s.val;a]) =
      range (cutLiftAxis l.group (ι s).val.1.val (ι s).val.2)
    rw [cutLiftAxis_range,hAxis,placedAxis,← range_comp]
    rfl
  obtain ⟨V,hV,hN,hFamily⟩ := WP.V5.Local.MarkedReference.exists_native_chamber_named_axis_retwist l.group K
    (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd) z hzK ι hι α hI hR
  refine ⟨V,hV,hN,fun u => ?_⟩
  obtain ⟨H,hCont,hZero,hFix,hDeck,hPhase⟩ := hFamily u
  refine ⟨H,hCont,hZero,hFix,hDeck,fun b s a p hp => ?_⟩
  have he : p = α s a := Subtype.ext hp
  exact congrArg Subtype.val (he.symm ▸ hPhase b s a)

include hDeck hAxis hCh hGroup in
theorem original_prescribed_native_pants_retwist
    (hi : Function.Injective κ)
    (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
      (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ e f, e ≠ f → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ f)))
    (hf : OrbitSurface.area l.group univ ≠ ⊤)
    (c : Fin D.components) (z : ℍ) (hz : z ∈ componentRegion Γ cut (C c))
    (_hGen : let hzK := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz.1
            (borderedGeometry l.group K z hzK hf (orderedCut_simple l.group κ hs)
              (orderedCut_disjoint l.group κ hd)).genus = 0)
    (_hEnds : let hzK := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz.1
             let B := borderedGeometry l.group K z hzK hf (orderedCut_simple l.group κ hs)
               (orderedCut_disjoint l.group κ hd)
             B.cusps + B.boundaries = 3) :
    ∃ V : Set U[z], IsOpen V ∧ V.Nonempty ∧
      ∀ u : Sides[c] → ℝ, ∃ H : unitInterval → U[z] ≃ₜ U[z],
        Continuous (fun b : unitInterval × U[z] => H b.1 b.2) ∧
        (∀ x, H 0 x = x) ∧ (∀ b x, x ∈ V → H b x = x) ∧
        (∀ (b : unitInterval) (a : L[z]) (x : U[z]),
          H b ⟨(a : SL(2,ℝ)) • x.val,pieceDomain_invariant l.group K z a _ x.property⟩ =
            ⟨(a : SL(2,ℝ)) • (H b x).val,pieceDomain_invariant l.group K z a _ (H b x).property⟩) ∧
        ∀ (b : unitInterval) (s : Sides[c]) (a : ℝ) (p : U[z]), p.val = T[s.val;a] →
          (H b p).val = T[s.val;(a + b.val * u s)] :=
  F.original_prescribed_native_chamber_retwist q Γ l cut hDeck hAxis C hCh hGroup hi hs hd c z hz

#print axioms original_prescribed_native_chamber_retwist
#print axioms original_prescribed_native_pants_retwist

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
