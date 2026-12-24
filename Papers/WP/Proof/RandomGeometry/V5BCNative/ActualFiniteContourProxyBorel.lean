import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteCuspUnitPairReadout
import Papers.WP.Proof.Local.BallBorel.QuotientCoordinates

/-! The exact physical finite cross-horocycle infimum is Borel by a
countable dense sampling of the same two horocycles. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups ENNReal unitInterval

namespace WP.V5.Brownian.BC

open MeasureTheory Common WPQStarClassCoupling WP.V5.Brownian.BC.Geometry
open FiniteWPAreaLaw CodeCoordinates WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.BallBorel WP.V5.Task2.CriticalMoving.Joint

private theorem rational_pair_inf_eq_sInf (f : ℝ×ℝ → ℝ)
    (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    (⨅ x : ℚ×ℚ, ENNReal.ofReal (f (x.1,x.2))).toReal = sInf (range f) := by
  let v (q : ℚ×ℚ) : ℝ×ℝ := ((q.1:ℝ),(q.2:ℝ))
  let b := ⨅ q : ℚ×ℚ, ENNReal.ofReal (f (v q))
  have hq : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  have hd : DenseRange v := hq.prodMap hq
  have hSet : IsClosed {p | b ≤ ENNReal.ofReal (f p)} :=
    isClosed_le continuous_const (ENNReal.continuous_ofReal.comp hc)
  have hSub : range v ⊆ {p | b ≤ ENNReal.ofReal (f p)} := by
    rintro _ ⟨q,rfl⟩
    exact iInf_le (fun q => ENNReal.ofReal (f (v q))) q
  have hLower (p : ℝ×ℝ) : b ≤ ENNReal.ofReal (f p) :=
    closure_minimal hSub hSet (hd p)
  have hFin : b ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ ((0,0):ℚ×ℚ))
  have hBd : BddBelow (range f) := ⟨0,by rintro _ ⟨p,rfl⟩; exact hn p⟩
  change b.toReal = sInf (range f)
  apply le_antisymm
  · refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨p,rfl⟩
    simpa only [ENNReal.toReal_ofReal (hn p)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hLower p)
  · have hMin : 0 ≤ sInf (range f) := Real.sInf_nonneg (by rintro _ ⟨p,rfl⟩; exact hn p)
    have hh : ENNReal.ofReal (sInf (range f)) ≤ b := le_iInf fun p =>
      ENNReal.ofReal_le_ofReal (csInf_le hBd (mem_range_self (v p)))
    simpa only [ENNReal.toReal_ofReal hMin] using ENNReal.toReal_mono hFin hh

private def unitLine (x : ℝ) : ℍ := ⟨⟨x,1⟩,one_pos⟩

private theorem continuous_unitLine : Continuous unitLine := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := WP.Geometry.HyperbolicModel.Axial.ParabolicDeformation.horizontal_dist_le 1 1 (by norm_num) x y
  simpa [unitLine,WP.Geometry.HyperbolicModel.Axial.ParabolicDeformation.horizontal] using h

private def actualFiniteContourLinePoint (n : ℕ) (t : StrictFiniteTree 0) (s : I) (x : ℝ) : ℍ :=
  chartAt (.inl t.val) (finitePhysicalLeafAddressAt t (nearestLeafIndex (actualFiniteContourLeafTimes n t) s)) •
    unitLine x

private theorem measurable_actualFiniteContourLinePoint (n : ℕ) (x : ℝ) :
    Measurable (fun p : StrictFiniteTree 0×I => actualFiniteContourLinePoint n p.1 p.2 x) := by
  have hIndex := measurable_nearestLeafIndex
    (fun q : StrictFiniteTree 0×I => actualFiniteContourLeafTimes n q.1) Prod.snd
    (fun i => (measurable_actualFiniteContourLeafTimes n i).comp measurable_fst) measurable_snd
  have hAddr : Measurable (fun q : StrictFiniteTree 0×Fin (n+1) => finitePhysicalLeafAddressAt q.1 q.2) :=
    measurable_from_prod_countable_left (fun i => measurable_finitePhysicalLeafAddressAt i)
  have h := measurable_chartAt.comp
      ((measurable_inl.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
        (hAddr.comp (measurable_fst.prodMk hIndex)))
  exact h.smul measurable_const

private theorem actual_finite_proxy_eq_rational_inf
    (F : ClassicalFiniteGeometrySource) (n : ℕ) (t : StrictFiniteTree 0) (s u : I) :
    actualFiniteContourProxyDistance F n t s u =
      (⨅ x : ℚ×ℚ, ENNReal.ofReal (orbitDistance (finiteCofiniteGroup F t).val
        (actualFiniteContourLinePoint n t s (x.1:ℝ)) (actualFiniteContourLinePoint n t u (x.2:ℝ)))).toReal := by
  let Γ := (finiteCofiniteGroup F t).val
  let l := finiteStrictLift F t
  let _ : DiscreteTopology l.group :=
    WP.V5.Stage1.CoherentLift.classicalLift_discrete (Deck Γ) Γ.property.2
  let q := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let f (p : ℝ×ℝ) := dist (q (actualFiniteContourLinePoint n t s p.1))
    (q (actualFiniteContourLinePoint n t u p.2))
  have hF (p : ℝ×ℝ) : f p = orbitDistance Γ (actualFiniteContourLinePoint n t s p.1)
      (actualFiniteContourLinePoint n t u p.2) := by
    dsimp only [f,q]
    rw [lift_distance Γ l]
    rfl
  have hLine (v : I) : Continuous (fun x => actualFiniteContourLinePoint n t v x) := by
    unfold actualFiniteContourLinePoint
    exact (isometry_smul ℍ (chartAt _ _ : PSL2)).continuous.comp continuous_unitLine
  have hContQ : Continuous q := WP.Geometry.HyperbolicModel.OrbitSurface.continuous_projection l.group
  have hCont : Continuous f := ((hContQ.comp (hLine s)).comp continuous_fst).dist
    ((hContQ.comp (hLine u)).comp continuous_snd)
  have hRat := rational_pair_inf_eq_sInf f hCont (fun _ => dist_nonneg)
  simp_rw [hF] at hRat
  rw [hRat]
  unfold actualFiniteContourProxyDistance
  apply congrArg sInf
  ext r
  change (∃ p ∈ range (fun x => q (actualFiniteContourLinePoint n t s x)),
    ∃ w ∈ range (fun x => q (actualFiniteContourLinePoint n t u x)), r = dist p w) ↔ r ∈ range f
  constructor
  · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    exact ⟨(x,y),rfl⟩
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨_,mem_range_self x,_,mem_range_self y,rfl⟩

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- Borel dependence of the literal finite proxy on the strict tree
and both exact contour arguments. -/
theorem measurable_actualFiniteContourProxyDistance
    (F : ClassicalFiniteGeometrySource) (n : ℕ) :
    Measurable (fun p : StrictFiniteTree 0×(I×I) => actualFiniteContourProxyDistance F n p.1 p.2.1 p.2.2) := by
  let A := StrictFiniteTree 0×(I×I)
  let groupAt (p : A) : SurfaceGroup := (finiteCofiniteGroup F p.1).val
  let left (p : A) : StrictFiniteTree 0×I := (p.1,p.2.1)
  let right (p : A) : StrictFiniteTree 0×I := (p.1,p.2.2)
  let point (x : ℝ) := fun p : StrictFiniteTree 0×I => actualFiniteContourLinePoint n p.1 p.2 x
  let sample (x : ℚ×ℚ) (p : A) : ℝ≥0∞ :=
    ENNReal.ofReal (orbitDistance (groupAt p) (point x.1 (left p)) (point x.2 (right p)))
  have hΓ : Measurable groupAt :=
    (measurable_subtype_coe.comp (measurable_finiteCofiniteGroup F)).comp measurable_fst
  have hLeft : Measurable left := measurable_fst.prodMk measurable_snd.fst
  have hRight : Measurable right := measurable_fst.prodMk measurable_snd.snd
  have hPoint (x : ℝ) : Measurable (point x) := measurable_actualFiniteContourLinePoint n x
  have hSample (x : ℚ×ℚ) : Measurable (sample x) :=
    ENNReal.measurable_ofReal.comp
      (measurable_orbitDistance_of_measurable hΓ ((hPoint x.1).comp hLeft) ((hPoint x.2).comp hRight))
  have hInf : Measurable (fun p : A => ⨅ x, sample x p) := Measurable.iInf hSample
  have hBorel : Measurable (fun p : A => (⨅ x, sample x p).toReal) :=
    ENNReal.measurable_toReal.comp hInf
  have hEq : (fun p : A => actualFiniteContourProxyDistance F n p.1 p.2.1 p.2.2) =
      (fun p : A => (⨅ x, sample x p).toReal) := funext (fun p =>
        actual_finite_proxy_eq_rational_inf F n p.1 p.2.1 p.2.2)
  rw [hEq]
  exact hBorel

end WP.V5.Brownian.BC
