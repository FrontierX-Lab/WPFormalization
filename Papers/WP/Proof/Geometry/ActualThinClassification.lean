import Papers.WP.Proof.Geometry.ThinAxisDichotomy
import Papers.WP.Proof.Geometry.HyperbolicThickClosed

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology ENNReal
open Set MeasureTheory
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.ActualSurface
open PrimitiveAxisBridge HyperbolicThin

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)

/-- Exact original Thick contact for every actual raw primitive axis:
short core or a point of its original projected trace in the original thick part. -/
theorem raw_axis_short_or_meets_thick (u : PrimitiveAxis (DeckGroup Γ) univ) :
    u.period < 2*epsilon ∨
      ∃ p ∈ OrbitSurface.projection Γ '' range u.axis, Thick (quotientSurface Γ hf) p := by
  rcases raw_short_or_thick_axis Γ u with hs | ⟨t,ht⟩
  · exact Or.inl hs
  · refine Or.inr ⟨OrbitSurface.projection Γ (u.axis t), ⟨u.axis t, ⟨t,rfl⟩,rfl⟩, ?_⟩
    exact (thick_projection_iff Γ hf (u.axis t)).mpr ht

/-- The same dichotomy on the existing actual unoriented primitive classes,
with original physical lengths and projected traces; no short Finset is assumed. -/
theorem class_short_or_meets_thick (c : Classes.Primitive Γ) :
    Classes.length Γ c < 2*epsilon ∨
      (Classes.trace Γ c ∩ {p | Thick (quotientSurface Γ hf) p}).Nonempty := by
  rcases raw_axis_short_or_meets_thick Γ hf (Classes.representative Γ c) with hs | ⟨p,hp,ht⟩
  · exact Or.inl hs
  · exact Or.inr ⟨p,hp,ht⟩

/-- All actual non-short primitive classes meet the now proved compact
thick part. This supplies the original thin-classification content before
constructing a whole-spectrum PrimitiveGeometry interface. -/
theorem class_meets_thick_of_not_short (c : Classes.Primitive Γ)
    (hc : 2*epsilon ≤ Classes.length Γ c) :
    ∃ p ∈ Classes.trace Γ c, Thick (quotientSurface Γ hf) p := by
  rcases class_short_or_meets_thick Γ hf c with hs | ⟨p,hp,ht⟩
  · exact (not_lt_of_ge hc hs).elim
  · exact ⟨p,hp,ht⟩

end WP.Geometry.HyperbolicModel.ActualSurface
