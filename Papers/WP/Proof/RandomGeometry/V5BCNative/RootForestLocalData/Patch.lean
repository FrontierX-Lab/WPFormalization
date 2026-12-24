import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestAddresses.Graft
import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.Centres

/-! Source and actual root-patch local data, from the OLD literal support.
The original incoming label is retained; no root/physical gauge is set zero. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootForestLocalData
open Common VertexRoot P0RootProposal RootForestAddresses
open WP.V5.Brownian.BC.Geometry

lemma lambda_of_local_data (c d : Code) (u : Vertex c) (v : Vertex d)
    (ha : vertexAngles c u=vertexAngles d v) (hL : incomingLabel c u=incomingLabel d v)
    (j : Fin 3) : vertexLambdas c u j=vertexLambdas d v j := by
  simp only [vertexLambdas,incomingLambda,ha,hL]

lemma centre_of_scaled_data (c d : Code) (u : Vertex c) (v : Vertex d)
    (a : ℝ) (ha : a≠0) (hang : vertexAngles c u=vertexAngles d v)
    (hLam : ∀ j,vertexLambdas c u j=a*vertexLambdas d v j) (j : Fin 3) :
    vertexCentre c u j=vertexCentre d v j := by
  have he : vertexLambdas c u=scaleTriple a (vertexLambdas d v) := funext hLam
  cases hv : vertexAngles d v with
  | none => simp [vertexCentre,hang,hv]
  | some ab =>
    rw [vertexCentre,hang,hv,vertexCentre,hv,he]
    apply DecorationPath.sideCentre_scale_any a ha (vertexLambdas d v)
    have h0 : vertexLambdas d v 0=incomingLambda d v := by simp [vertexLambdas,hv]
    rw [h0]
    exact Real.exp_ne_zero _

lemma actual_patch_data (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (i : InteriorIndex d.1) (u : Vertex (.inr w)) (hu : u.val=(patchInterior d i).val) :
    vertexAngles (.inr w) u=vertexAngles (P0RootProposal.patchCode d) (patchInterior d i) ∧
    incomingLabel (.inr w) u=incomingLabel (P0RootProposal.patchCode d) (patchInterior d i) ∧
    (∀ j : Fin 3,vertexLambdas (.inr w) u j=
      vertexLambdas (P0RootProposal.patchCode d) (patchInterior d i) j) ∧
    ∀ j : Fin 3,vertexCentre (.inr w) u j=
      vertexCentre (P0RootProposal.patchCode d) (patchInterior d i) j := by
  obtain ⟨v,hv,ha,hL⟩ := hd.2.2.2.1 i
  have he : u=v := Subtype.ext (hu.trans hv.symm)
  subst v
  have hLam := lambda_of_local_data (.inr w) (P0RootProposal.patchCode d) u (patchInterior d i) ha hL
  refine ⟨ha,hL,hLam,?_⟩
  intro j
  exact centre_of_scaled_data (.inr w) (P0RootProposal.patchCode d) u (patchInterior d i) 1 one_ne_zero ha
    (by intro k;simpa only [one_mul] using hLam k) j

end WP.V5.Brownian.BC.RootForestLocalData
