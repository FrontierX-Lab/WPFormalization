import Papers.WP.Proof.Geometry.HyperbolicDisjointAxisClasses

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original disjoint-representatives alternative for arbitrary actual
raw primitive axes on the same actual quotient surface. Positivity of both
homotopy classes and the needed endpoint classification are derived from the
original free homotopies; no extra geometric premises remain. -/
theorem primitiveAxis_disjoint_representatives
    (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (huf : (primitiveLoop Γ u).UnorientedFreelyHomotopic f)
    (hvg : (primitiveLoop Γ v).UnorientedFreelyHomotopic g)
    (hd : Disjoint f.trace g.trace) :
    Classes.classOf Γ u = Classes.classOf Γ v ∨
      Disjoint (OrbitSurface.projection Γ '' range u.axis)
        (OrbitSurface.projection Γ '' range v.axis) := by
  have hfpos := positiveHomotopyLength_of_unorientedFreelyHomotopic _ _
    (primitiveLoop_positiveHomotopyLength Γ u) huf
  have hgpos := positiveHomotopyLength_of_unorientedFreelyHomotopic _ _
    (primitiveLoop_positiveHomotopyLength Γ v) hvg
  obtain ⟨F, γ, hF, hendγ, hγ⟩ :=
    exists_hyperbolic_deck_lift_of_positiveHomotopyLength Γ f hfpos
  obtain ⟨H, δ, hH, hendδ, hδ⟩ :=
    exists_hyperbolic_deck_lift_of_positiveHomotopyLength Γ g hgpos
  have hpγ := primitive_of_simple_hyperbolic_lift Γ f hf F (congrFun hF) γ hendγ hγ
  have hpδ := primitive_of_simple_hyperbolic_lift Γ g hg H (congrFun hH) δ hendδ hδ
  let u' := primitiveAxis Γ γ hγ hpγ
  let v' := primitiveAxis Γ δ hδ hpδ
  have hfu : f.FreelyHomotopic (primitiveLoop Γ u') :=
    freelyHomotopic_primitiveLoop_of_lift Γ f F hF γ hendγ hγ hpγ
  have hgv : g.FreelyHomotopic (primitiveLoop Γ v') :=
    freelyHomotopic_primitiveLoop_of_lift Γ g H hH δ hendδ hδ hpδ
  have huu : Classes.classOf Γ u = Classes.classOf Γ u' :=
    (primitiveLoop_unorientedFreelyHomotopic_iff Γ u u').mp
      (unorientedFreelyHomotopic_trans_freelyHomotopic _ _ _ huf hfu)
  have hvv : Classes.classOf Γ v = Classes.classOf Γ v' :=
    (primitiveLoop_unorientedFreelyHomotopic_iff Γ v v').mp
      (unorientedFreelyHomotopic_trans_freelyHomotopic _ _ _ hvg hgv)
  rcases canonical_classes_equal_or_disjoint Γ f g hf hg F H (congrFun hF) (congrFun hH)
    γ δ hendγ hendδ hγ hδ hpγ hpδ hd with heq | hdisj
  · exact Or.inl (huu.trans (heq.trans hvv.symm))
  · right
    have hutrace := primitiveAxis_projected_trace_compatible_unconditional Γ u u'
      ((Classes.class_eq_iff Γ u u').mp huu)
    have hvtrace := primitiveAxis_projected_trace_compatible_unconditional Γ v v'
      ((Classes.class_eq_iff Γ v v').mp hvv)
    rw [hutrace, hvtrace]
    exact hdisj

/-- The exact original alternative for the constructed actual unoriented
primitive conjugacy quotient and its existing representative and trace. -/
theorem primitiveClass_disjoint_representatives (c d : Classes.Primitive Γ)
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (hcf : (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic f)
    (hdg : (primitiveLoop Γ (Classes.representative Γ d)).UnorientedFreelyHomotopic g)
    (hd : Disjoint f.trace g.trace) : c = d ∨ Disjoint (Classes.trace Γ c) (Classes.trace Γ d) := by
  have h := primitiveAxis_disjoint_representatives Γ (Classes.representative Γ c)
    (Classes.representative Γ d) f g hf hg hcf hdg hd
  simpa only [Classes.class_representative, Classes.trace] using h

/-- Distinct actual primitive classes with disjoint original simple
representatives have genuinely disjoint actual geodesic traces. -/
theorem primitiveClass_traces_disjoint_of_ne (c d : Classes.Primitive Γ) (hne : c ≠ d)
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (hcf : (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic f)
    (hdg : (primitiveLoop Γ (Classes.representative Γ d)).UnorientedFreelyHomotopic g)
    (hd : Disjoint f.trace g.trace) : Disjoint (Classes.trace Γ c) (Classes.trace Γ d) :=
  (primitiveClass_disjoint_representatives Γ c d f g hf hg hcf hdg hd).resolve_left hne

end WP.Geometry.HyperbolicModel.FreeLoops
