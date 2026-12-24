import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteChainCompletion.Finite
import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.Region

/-! Every bounded address region of the SAME infinite tree embeds in its
literal finite completion, preserving addresses and ALL local data. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteChainCompletion
open Common VertexRoot FirstCut HeadBlob RootForestLocalData
open WP.V5.Brownian.BC.Geometry

abbrev BoundedVertex (c : Code) (h : ℕ) :=
  {v : Vertex c // ∀ p : List Bool,v.val=some p → p.length<h}

def outside (w : Spine 0) (h : ℕ) (v : BoundedVertex (.inr w) h) :
    OutsideVertices (.inr w) (spinePath w h) :=
  ⟨v.val,by
    rintro ⟨p,hp,hpre⟩
    have hlen := hpre.length_le
    rw [spinePath_length] at hlen
    exact (not_lt_of_ge hlen) (v.property p hp)⟩

def finiteOutside (w : Spine 0) (h : ℕ) (v : BoundedVertex (.inr w) h) :
    OutsideVertices (.inl (completion w h)) (spinePath w h) :=
  (graftOutsideEquiv w (completion w h) h .nil (actual_completion_decode w h)).symm (outside w h v)

def intoFinite (w : Spine 0) (h : ℕ) (v : BoundedVertex (.inr w) h) : Vertex (.inl (completion w h)) :=
  (finiteOutside w h v).val

lemma actual_intoFinite_address (w : Spine 0) (h : ℕ) (v : BoundedVertex (.inr w) h) :
    (intoFinite w h v).val=v.val.val := rfl

lemma actual_intoFinite_data (w : Spine 0) (h : ℕ) (v : BoundedVertex (.inr w) h) :
    vertexAngles (.inl (completion w h)) (intoFinite w h v)=vertexAngles (.inr w) v.val ∧
      incomingLabel (.inl (completion w h)) (intoFinite w h v)=incomingLabel (.inr w) v.val := by
  have hh := graftOutsideEquiv_data w (completion w h) h .nil (actual_completion_decode w h)
    (finiteOutside w h v)
  have he : graftOutsideEquiv w (completion w h) h .nil (actual_completion_decode w h)
      (finiteOutside w h v)=outside w h v :=
    (graftOutsideEquiv w (completion w h) h .nil (actual_completion_decode w h)).apply_symm_apply _
  rw [he] at hh
  exact hh

lemma actual_intoFinite_lambdas (w : Spine 0) (h : ℕ) (v : BoundedVertex (.inr w) h) (j : Fin 3) :
    vertexLambdas (.inl (completion w h)) (intoFinite w h v) j=vertexLambdas (.inr w) v.val j := by
  have hh := actual_intoFinite_data w h v
  simp only [vertexLambdas,incomingLambda,hh.1,hh.2]

lemma actual_intoFinite_centres (w : Spine 0) (h : ℕ) (v : BoundedVertex (.inr w) h) (j : Fin 3) :
    vertexCentre (.inl (completion w h)) (intoFinite w h v) j=vertexCentre (.inr w) v.val j := by
  have hh := actual_intoFinite_data w h v
  have hL : vertexLambdas (.inl (completion w h)) (intoFinite w h v)=vertexLambdas (.inr w) v.val :=
    funext (actual_intoFinite_lambdas w h v)
  simp only [vertexCentre,hh.1,hL]

lemma actual_intoFinite_injective (w : Spine 0) (h : ℕ) : Function.Injective (intoFinite w h) := by
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun u : Vertex (.inl (completion w h)) => u.val) hab

end WP.V5.Brownian.BC.FiniteChainCompletion
