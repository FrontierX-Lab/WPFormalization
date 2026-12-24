import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Centre

/-! The normalized chart finite product is Borel on the original Code space.
The existence or measurable choice of a realization is not assumed. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.CodeCoordinates
open MeasureTheory WP.V5.Brownian.BC.Geometry Common SideDevelopment WP.V5.Local

@[fun_prop] theorem measurable_addressDevelopment (p : List Bool) :
    Measurable (fun c : Code => addressDevelopment c p) := by
  induction p using List.reverseRecOn with
  | nil =>
    simp only [addressDevelopment,List.reverseRecOn_nil,vertexCentre,vertexAngles,rootVertex,Option.bind_none]
    exact (continuous_developingStep 0 0).measurable.comp
      (measurable_const.add (measurable_addressCentre [] 0))
  | append_singleton p b ih =>
    simp only [addressDevelopment,List.reverseRecOn_concat]
    exact ih.mul ((continuous_developingStep (childSide b) 0).measurable.comp
      ((measurable_addressCentre p (childSide b)).add (measurable_addressCentre (p++[b]) 0)))

theorem measurable_actual_address_chart {A : Type*} [MeasurableSpace A]
    (c : A → Code) (hc : Measurable c) (D : ∀a,DevelopingAtlas (c a))
    (p : List Bool) (hp : ∀a,ValidAddress (c a) p) :
    Measurable (fun a => (D a).chart (addressVertex (c a) p (hp a))) := by
  simp_rw [actual_chart_eq_addressDevelopment]
  exact (measurable_addressDevelopment p).comp hc

instance addressMeasurableSpace : MeasurableSpace (List Bool) := ⊤
instance addressMeasurableSingleton : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩

def chartAt (c : Code) : Option (List Bool) → PSL2
  | none => 1
  | some p => addressDevelopment c p

@[fun_prop] theorem measurable_chartAt :
    Measurable (fun q : Code × Option (List Bool) => chartAt q.1 q.2) := by
  apply measurable_prod_option
  · exact measurable_const
  · exact measurable_from_prod_countable_left measurable_addressDevelopment

theorem actual_chart_eq_chartAt {c : Code} (D : DevelopingAtlas c) (v : Vertex c) :
    D.chart v = chartAt c v.val := by
  rcases v with ⟨p,h⟩
  cases p with
  | none => exact D.root_chart
  | some p => exact actual_chart_eq_addressDevelopment D p h

theorem measurable_actual_chart_family {A : Type*} [MeasurableSpace A]
    (c : A → Code) (hc : Measurable c) (D : ∀a,DevelopingAtlas (c a))
    (v : ∀a,Vertex (c a)) (hv : Measurable (fun a => (v a).val)) :
    Measurable (fun a => (D a).chart (v a)) := by
  simp_rw [actual_chart_eq_chartAt]
  exact measurable_chartAt.comp (hc.prodMk hv)

theorem measurable_actual_developed_point_family {A : Type*} [MeasurableSpace A]
    (c : A → Code) (hc : Measurable c) (D : ∀a,DevelopingAtlas (c a))
    (v : ∀a,Vertex (c a)) (hv : Measurable (fun a => (v a).val))
    (z : A → ℍ) (hz : Measurable z) :
    Measurable (fun a => (D a).chart (v a) • z a) :=
  (measurable_actual_chart_family c hc D v hv).smul hz

end WP.V5.Brownian.BC.CodeCoordinates
