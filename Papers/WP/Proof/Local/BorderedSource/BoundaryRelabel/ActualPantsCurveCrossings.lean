import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMaximalFineCutPants
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Finite

/-! Finite intersection counts on the original closed geodesics and
maximality of the reference cuff system in the actual cofinite surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.Local.MarkedReference
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}

/-- A finite ordered simple multicurve on the same original surface has
at most the physical cuff rank of the reference pants decomposition. -/
theorem actual_original_simple_cut_rank_le_pants_dimension
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C : ReferencePants R P g) {m : ℕ} (a : Fin m → PSLAxis R.val) (ha : IsSimpleCut R.val a) :
    m ≤ pantsDimension g n := by
  let κ := prescribedNativeTuple R.val l a
  let hκ := prescribedNativeTuple_simple_disjoint R.val l a ha
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  let D := cutData l.group κ hκ.1 hκ.2.1 hκ.2.2 hf β
  have hGenus := actual_reference_geometricGenus R l hf P C
  have hEuler := cut_euler l.group κ hκ.1 hκ.2.1 hκ.2.2 hf β
  change (∑ i : Fin D.components, D.genus i) + m + 1 =
    CompleteFiniteType.geometricGenus l.group hf + D.components at hEuler
  rw [hGenus] at hEuler
  have hStable := native_marked_vertex_stable l.group κ hκ.1 hκ.2.1 hκ.2.2 hf β
  have hDim := pantsDimension_cut_add D C.stable hStable hEuler
  omega

/-- A simple original geodesic disjoint from every distinct cuff in a
full reference system must already be one of its unoriented cuffs. -/
theorem actual_pants_cuff_intersection_or_member
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C : ReferencePants R P g) (a : PSLAxis R.val)
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period)) :
    (∃ i, curveTrace a = curveTrace (C.axis i)) ∨
      ∃ i, (curveTrace a ∩ curveTrace (C.axis i)).Nonempty := by
  by_contra! h
  let m := pantsDimension g n
  let A : Fin (m + 1) → PSLAxis R.val := Fin.lastCases a C.axis
  have hSimple : IsSimpleCut R.val A := by
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have ha' : InjOn (fun t => projection R.val (a.axis t)) (Ico 0 a.period) := ha
        simpa only [A,Fin.lastCases_last] using ha'
      · simpa only [A,Fin.lastCases_castSucc] using C.simple j
    · intro i j
      refine Fin.lastCases ?_ (fun k => ?_) i
      · refine Fin.lastCases ?_ (fun k => ?_) j
        · exact fun hne => (hne rfl).elim
        · intro _
          simp only [A,Fin.lastCases_last,Fin.lastCases_castSucc]
          exact Set.disjoint_iff_inter_eq_empty.mpr (h.2 k)
      · refine Fin.lastCases ?_ (fun q => ?_) j
        · intro _
          simp only [A,Fin.lastCases_last,Fin.lastCases_castSucc]
          exact (Set.disjoint_iff_inter_eq_empty.mpr (h.2 k)).symm
        · intro hne
          simp only [A,Fin.lastCases_castSucc]
          exact C.disjoint k q (fun he => hne (congrArg Fin.castSucc he))
  have hBound := actual_original_simple_cut_rank_le_pants_dimension l C A hSimple
  omega

set_option maxHeartbeats 900000 in
-- Both native primitive parameter periods are reduced before using the finite intersections.
/-- Two distinct original primitive geodesic traces intersect in a finite
set of actual points of the original cofinite quotient. -/
theorem actual_distinct_cuff_trace_intersection_finite
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : PSLAxis R.val) (hne : curveTrace a ≠ curveTrace b) :
    (curveTrace a ∩ curveTrace b).Finite := by
  let A : Fin 2 → PSLAxis R.val := fun i => if i = 0 then a else b
  let C := prescribedNativeTuple R.val l A 0
  let D := prescribedNativeTuple R.val l A 1
  let e := WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l
  have hA₀ : A 0 = a := ite_eq_left rfl
  have hA₁ : A 1 = b := ite_eq_right (by decide)
  have hC : e '' Classes.trace l.group C = curveTrace a :=
    (prescribedNativeTuple_trace R.val l A 0).trans (congrArg (pslAxisTrace R.val) hA₀)
  have hD : e '' Classes.trace l.group D = curveTrace b :=
    (prescribedNativeTuple_trace R.val l A 1).trans (congrArg (pslAxisTrace R.val) hA₁)
  have hCD : C ≠ D := by
    intro h
    apply hne
    rw [←hC,←hD,h]
  let u := Classes.representative l.group C
  let v := Classes.representative l.group D
  have hDiff : Classes.classOf l.group u ≠ Classes.classOf l.group v := by
    simpa only [u,v,Classes.class_representative] using hCD
  have hFin := WP.V5.Stage1.FinitePrimitive.intersectionParameters_finite l.group u v hDiff
  let q (p : ℝ × ℝ) := e (OrbitSurface.projection l.group (v.axis p.1))
  apply (hFin.image q).subset
  intro x hx
  rw [←hC] at hx
  obtain ⟨y,hy,he⟩ := hx.1
  have hxD : x ∈ e '' Classes.trace l.group D := hD.symm ▸ hx.2
  obtain ⟨z,hz,hzE⟩ := hxD
  have hYZ : y = z := e.injective (he.trans hzE.symm)
  subst z
  obtain ⟨u₀,⟨s,rfl⟩,hs⟩ := hy
  obtain ⟨v₀,⟨t,rfl⟩,ht⟩ := hz
  obtain ⟨s₀,d,hs₀,hS⟩ := FiniteCut.axis_period_reduction l.group C s
  obtain ⟨t₀,c,ht₀,hT⟩ := FiniteCut.axis_period_reduction l.group D t
  have hY₀ : OrbitSurface.projection l.group (u.axis s₀) = y := by
    rwa [hS,OrbitSurface.projection_smul] at hs
  have hZ₀ : OrbitSurface.projection l.group (v.axis t₀) = y := by
    rwa [hT,OrbitSurface.projection_smul] at ht
  exact ⟨(t₀,s₀),⟨ht₀,hs₀,hZ₀.trans hY₀.symm⟩,(congrArg e hZ₀).trans he⟩

end WP.V5.BoundaryRelabelProposal
