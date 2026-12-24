import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideChartPoints
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideChartDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideActualFibre

/-! The angular inverse in each contributing chart reads back its exact
original complete forest coordinate point and its selected physical root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open Common VertexRoot CyclicReroot FiniteUniformRootMark FiniteAnySidePriorProposal
open FiniteForestCoding RootPrefixGeometry MeasureTheory Set
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

abbrev AnySidePointFibre (q : MarkedCode) :=
  {u : AnySideKeyFibre q.1.numLeaves ⟨q.1,q.2.2.1⟩ // q.2.1 ∈ anySideKeyImage u}

private def anySidePointInput (q : MarkedCode) (u : AnySidePointFibre q) :
    AnySideInputAngles u.val.val :=
  let v := u.val.val
  let x := cast (congrArg (fun v : AnySideChartKey => Coordinates v.1) u.val.property.symm) q.2.1
  (forestFixedAngularReroot v.2.1 v.2.2.1 v.1.val).symm x

private theorem anySidePointInput_domain (q : MarkedCode) (u : AnySidePointFibre q) :
    anySidePointInput q u ∈ forestFixedAngleDomain u.val.val.2.1 u.val.val.2.2.1 := by
  let v := u.val.val
  let E := forestFixedAngularReroot v.2.1 v.2.2.1 v.1.val
  let x := cast (congrArg (fun v : AnySideChartKey => Coordinates v.1) u.val.property.symm) q.2.1
  have hx := u.property
  unfold anySideKeyImage at hx
  split_ifs at hx
  · change x ∈ E '' _ at hx
    obtain ⟨y,hy,hE⟩ := hx
    change E.symm x ∈ _
    rw [← hE, E.symm_apply_apply]
    exact hy
  · exact hx.elim

private theorem forestReadout_packed_angles (q : MarkedCode) (u : AnySidePointFibre q) :
    anySideAngularReadout u.val.val (anySidePointInput q u) = forgetMark q := by
  let v := u.val.val
  let E := forestFixedAngularReroot v.2.1 v.2.2.1 v.1.val
  let x := cast (congrArg (fun v : AnySideChartKey => Coordinates v.1) u.val.property.symm) q.2.1
  have hOld : E (anySidePointInput q u) = x := E.apply_symm_apply x
  change (⟨anySideChartTargetShape v,E (anySidePointInput q u)⟩ : FiniteTree) = _
  rw [hOld]
  let key : AnySideChartKey := ⟨q.1,q.2.2.1⟩
  let build (w : AnySideChartKey) (y : Coordinates w.1) : FiniteTree := ⟨w.1,y⟩
  have hCast {a b : AnySideChartKey} (e : a = b) (y : Coordinates b.1) :
      build a (cast (congrArg (fun v : AnySideChartKey => Coordinates v.1) e.symm) y) =
        build b y := by cases e; rfl
  exact hCast u.val.property q.2.1

private theorem codeMarkedAddress_eq_of_key_eq (q r : MarkedCode)
    (hT : forgetMark q = forgetMark r)
    (hKey : (⟨q.1,q.2.2.1⟩ : AnySideChartKey) = ⟨r.1,r.2.2.1⟩) :
    (finiteMarkedVertex q).val = (finiteMarkedVertex r).val := by
  obtain ⟨s,x,i,a,z⟩ := q
  obtain ⟨s',x',i',a',z'⟩ := r
  have hs : s = s' := congrArg Sigma.fst hT
  subst s'
  have hx : x = x' := eq_of_heq (Sigma.mk.inj hT).2
  subst x'
  have hi : i = i' := eq_of_heq (Sigma.mk.inj hKey).2
  subst i'
  rfl

private def anySidePointForest (q : MarkedCode) (u : AnySidePointFibre q) :
    actualForestChartFibre q := by
  let v := u.val.val
  let x := anySidePointInput q u
  let z := q.2.2.2.2
  let f := anySideSourceSeed v x z
  let r := (cyclicMarkedCode^[v.1.val]) (fullForestMarkedCode f)
  have hDomain := anySidePointInput_domain q u
  have hCells : ForestCellSupport f := ⟨hDomain.1,fun j => hDomain.2 j trivial⟩
  have hOut := anySideSourceSeed_readout v x z
  have hT : forgetMark r = forgetMark q :=
    hOut.1.trans (forestReadout_packed_angles q u)
  have hf : forestRerootTree f v.1.val = forgetMark q :=
    (forestRerootTree_underlying f v.1.val).symm.trans hT
  have hSize : (fullForestTree f).1.numLeaves = q.1.numLeaves := by
    have h := congrArg (fun t : FiniteTree => t.1.numLeaves) hf
    change (afterLeafSuccessors (fullForestTree f).1 v.1.val).numLeaves = q.1.numLeaves at h
    rwa [afterLeafSuccessors_numLeaves] at h
  let k : Fin ((fullForestTree f).1.numLeaves + 1) := ⟨v.1.val,hSize.symm ▸ v.1.isLt⟩
  have hKey : (⟨r.1,r.2.2.1⟩ : AnySideChartKey) = ⟨q.1,q.2.2.1⟩ :=
    hOut.2.trans u.val.property
  have hM := codeMarkedAddress_eq_of_key_eq r q hT hKey
  refine ⟨⟨forestVertexGeometry f,k⟩,hCells,hf,?_⟩
  change (finiteMarkedVertex ((cyclicMarkedCode^[v.1.val]) (fullForestMarkedCode f))).val =
    (finiteMarkedVertex q).val
  exact hM

private theorem codeKey_eq_of_markedAddress_eq (q r : MarkedCode)
    (hT : forgetMark q = forgetMark r)
    (hMark : (finiteMarkedVertex q).val = (finiteMarkedVertex r).val) :
    (⟨q.1,q.2.2.1⟩ : AnySideChartKey) = ⟨r.1,r.2.2.1⟩ := by
  obtain ⟨s,x,i,a,z⟩ := q
  obtain ⟨s',x',i',a',z'⟩ := r
  have hs : s = s' := congrArg Sigma.fst hT
  subst s'
  have hx : x = x' := eq_of_heq (Sigma.mk.inj hT).2
  subst x'
  have hi : i = i' := (indexEquiv ⟨s,x⟩).injective (Subtype.ext hMark)
  subst i'
  rfl

private theorem inputAngle_cast_of_readout {s t : Shape} (h : s = t)
    (x : Coordinates s) (y : Coordinates t) (hEq : (⟨s,x⟩ : FiniteTree) = ⟨t,y⟩) :
    x = cast (congrArg Coordinates h.symm) y := by
  subst t
  exact eq_of_heq (Sigma.mk.inj hEq).2

private theorem chartPoint_input_eq_of_angle {q : MarkedCode} (u : AnySidePointFibre q)
    (x : AnySideInputAngles u.val.val) (h : anySideAngularReadout u.val.val x = forgetMark q) :
    anySidePointInput q u = x := by
  let v := u.val.val
  let E := forestFixedAngularReroot v.2.1 v.2.2.1 v.1.val
  let y := cast (congrArg (fun v : AnySideChartKey => Coordinates v.1) u.val.property.symm) q.2.1
  have hCast : E x = y :=
    inputAngle_cast_of_readout (congrArg Sigma.fst u.val.property) (E x) q.2.1 h
  change E.symm y = x
  rw [← hCast,E.symm_apply_apply]

private theorem anySidePointForest_injective (q : MarkedCode) :
    Function.Injective (anySidePointForest q) := by
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  have hRecover (u : AnySidePointFibre q) :
      (⟨(⟨(anySidePointForest q u).val.2.val,u.val.val.1.isLt⟩ : Fin (q.1.numLeaves + 1)),
        (anySidePointForest q u).val.1.1,
        fun j => ((anySidePointForest q u).val.1.2.2 j).1,
        (anySidePointForest q u).val.1.2.1.2⟩ : AnySideChartIndex q.1.numLeaves) = u.val.val :=
    rfl
  have hEq {a b : RootedForestVertexGeometry q.2.2.2.2} (h : a = b)
      (ha : a.2.val < q.1.numLeaves + 1) (hb : b.2.val < q.1.numLeaves + 1) :
      (⟨(⟨a.2.val,ha⟩ : Fin (q.1.numLeaves + 1)),a.1.1,
        fun j => (a.1.2.2 j).1,a.1.2.1.2⟩ : AnySideChartIndex q.1.numLeaves) =
      ⟨(⟨b.2.val,hb⟩ : Fin (q.1.numLeaves + 1)),b.1.1,
        fun j => (b.1.2.2 j).1,b.1.2.1.2⟩ := by cases h; rfl
  exact (hRecover u).symm.trans
    ((hEq (congrArg Subtype.val h) u.val.val.1.isLt v.val.val.1.isLt).trans (hRecover v))

private theorem anySidePointForest_surjective (q : MarkedCode) :
    Function.Surjective (anySidePointForest q) := by
  intro a
  let f := forestVertexGeometryLift a.val.1 q.2.2.2.2
  let m := a.val.2.val
  have hSize : (fullForestTree f).1.numLeaves = q.1.numLeaves := by
    have h := congrArg (fun t : FiniteTree => t.1.numLeaves) a.property.2.1
    change (afterLeafSuccessors (fullForestTree f).1 m).numLeaves = q.1.numLeaves at h
    rwa [afterLeafSuccessors_numLeaves] at h
  let k : Fin (q.1.numLeaves + 1) := ⟨m,hSize ▸ a.val.2.isLt⟩
  let v : AnySideChartIndex q.1.numLeaves :=
    ⟨k,f.1,fun j => (f.2.2 j).1,f.2.1.2.1⟩
  let x : AnySideInputAngles v := ⟨f.2.1.1,fun j => (f.2.2 j).2⟩
  have hf : anySideSourceSeed v x q.2.2.2.2 = f := rfl
  have hOut := anySideSourceSeed_readout v x q.2.2.2.2
  let r := (cyclicMarkedCode^[m]) (fullForestMarkedCode f)
  change forgetMark ((cyclicMarkedCode^[m]) (fullForestMarkedCode
    (anySideSourceSeed v x q.2.2.2.2))) = _ ∧ _ at hOut
  rw [hf] at hOut
  have hT : forgetMark r = forgetMark q :=
    (forestRerootTree_underlying f m).trans a.property.2.1
  have hKey : (⟨r.1,r.2.2.1⟩ : AnySideChartKey) = ⟨q.1,q.2.2.1⟩ :=
    codeKey_eq_of_markedAddress_eq r q hT a.property.2.2
  have hv : anySideChartKey v = ⟨q.1,q.2.2.1⟩ := hOut.2.symm.trans hKey
  let u : AnySideKeyFibre q.1.numLeaves ⟨q.1,q.2.2.1⟩ := ⟨v,hv⟩
  have hCount : anySideChartLeafCount v = q.1.numLeaves + 1 :=
    (forestLeafCount_eq_fullForestTree_size f).trans (congrArg (fun n => n+1) hSize)
  have hDomain : x ∈ forestFixedAngleDomain v.2.1 v.2.2.1 :=
    ⟨a.property.1.1,fun j _ => a.property.1.2 j⟩
  have hRead : anySideAngularReadout v x = forgetMark q := hOut.1.symm.trans hT
  have hCast := inputAngle_cast_of_readout (congrArg Sigma.fst hv)
    (forestFixedAngularReroot v.2.1 v.2.2.1 v.1.val x) q.2.1 hRead
  have hImage : q.2.1 ∈ anySideKeyImage u := by
    unfold anySideKeyImage
    rw [ite_eq_left hCount]
    exact ⟨x,hDomain,hCast⟩
  let b : AnySidePointFibre q := ⟨u,hImage⟩
  have hb : anySidePointInput q b = x := chartPoint_input_eq_of_angle b x hRead
  refine ⟨b,Subtype.ext ?_⟩
  have hG : (anySidePointForest q b).val.1 = a.val.1 := by
    change forestVertexGeometry (anySideSourceSeed v (anySidePointInput q b) q.2.2.2.2) = _
    rw [hb,hf]
    rfl
  have hRank : (anySidePointForest q b).val.2.val = a.val.2.val := rfl
  have hEq {x y : RootedForestVertexGeometry q.2.2.2.2} (e : x.1 = y.1)
      (h : x.2.val = y.2.val) : x = y := by
    obtain ⟨x,m⟩ := x
    obtain ⟨y,n⟩ := y
    change x = y at e
    subst y
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h))
  exact hEq hG hRank

/-- Each original discrete chart containing the point contributes
one literal actual forest chart, with the original inverse degree. -/
def anySidePointFibreEquiv (q : MarkedCode) : AnySidePointFibre q ≃ actualForestChartFibre q :=
  Equiv.ofBijective (anySidePointForest q)
    ⟨anySidePointForest_injective q,anySidePointForest_surjective q⟩

theorem anySidePointFibre_weight (q : MarkedCode) (u : AnySidePointFibre q) :
    anySideChartWeight u.val.val =
      (actualForestChartDegree q (anySidePointFibreEquiv q u) : ℝ≥0∞)⁻¹ := by
  change (VertexRoot.totalDegree u.val.val.2.1 : ℝ≥0∞)⁻¹ =
    ((u.val.val.2.1.shape.numLeaves + 1 : ℕ) : ℝ≥0∞)⁻¹
  rw [VertexRoot.totalDegree,leafIndex_card]

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
