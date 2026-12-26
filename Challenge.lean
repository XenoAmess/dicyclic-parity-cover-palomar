module

public import Std

@[expose] public section
section -- Counts
namespace Dicyclic.Counts
private def total {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum
structure Domain (X : Type) where
  items : List X
  distinct : items.Nodup
  complete : ∀ x : X, x ∈ items
namespace Domain
variable {X Y : Type}
def sum (A : Domain X) (f : X → Nat) := (A.items.map f).sum
def count [DecidableEq Y] (A : Domain X) (t : X → Y) (p : X → Bool) (y : Y) := A.sum (fun x => if t x = y ∧ p x = true then 1 else 0)
end Domain
namespace Domain
open Lean.Grind
variable {X Y Z : Type}
def card (A : Domain X) := A.sum fun _ => 1
variable [IntModule X] [IntModule Y] [DecidableEq X] [DecidableEq Y]
end Domain
structure Model (S T : Type) [DecidableEq T] where
  points : Domain S
  shapes : Domain T
  tag : S → T
  rep : T → S
  rep_tag : ∀ t, tag (rep t) = t
  below : S → S → Bool
  top : S
  below_top : ∀ x, below x top = true
  refl : ∀ x, below x x = true
  join : S → S → S
  join_le : ∀ u v x, below (join u v) x = true ↔ below u x = true ∧ below v x = true
  order : T → Nat
  strict : ∀ x y, below x y = true → x ≠ y → order (tag x) < order (tag y)
  homogeneous : ∀ x y, tag x = tag y → ∀ t,
    points.count tag (fun u => below u x) t = points.count tag (fun u => below u y) t
  index : T → Nat
  positive : ∀ t, 0 < index t
  divides : ∀ x y, below x y = true → index (tag y) ∣ index (tag x)
namespace Model
variable {S T : Type} [DecidableEq T] (M : Model S T)
def n (a b : T) := M.points.count M.tag (fun u => M.below u (M.rep a)) b
def wt (u : S) := M.index (M.tag u)
variable [DecidableEq S]
def fiber (f : S → S → Nat) (d : S) := M.points.sum fun u => M.points.sum fun v => if M.join u v = d then f u v else 0
def mass (d : S) := M.fiber (fun u v => M.wt u * M.wt v) d
def F (t : T) := M.mass (M.rep t)
def properSum (t : T) := M.shapes.sum (fun b => M.n t b * (if M.order b < M.order t then M.F b else 0))
def allPairs (t : T) := (M.shapes.sum fun b => M.n t b * M.index b) ^ 2
def above (d : S) := M.points.sum fun e => if M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d) then 1 else 0
def chainFactor (t : T) := M.n (M.tag M.top) t + M.shapes.sum (fun b => M.n (M.tag M.top) b * (if M.order b = 2 * M.order t then M.n b t else 0))
def scale (u v : S) := M.wt u * M.wt v / M.wt (M.join u v)
end Model
namespace Model
open Lean.Grind
variable {S T : Type} [DecidableEq T] (M : Model S T) (Q : S → Type)
    [∀ d, IntModule (Q d)] [∀ d, DecidableEq (Q d)]
def doubleZero {X : Type} [IntModule X] [DecidableEq X] (x : X) : Nat := if x + x = 0 then 1 else 0
def invElt {X : Type} [IntModule X] (x : X) : Prop := x + x = 0 ∧ x ≠ 0
def covers (d e : S) : Prop := M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d)
instance {X : Type} [IntModule X] [DecidableEq X] (x : X) : Decidable (invElt x) := by
  unfold invElt
  infer_instance
instance (d e : S) : Decidable (M.covers d e) := by
  unfold covers
  infer_instance
structure Quotients where
  space : ∀ d, Domain (Q d)
  cardinality : ∀ d, (space d).card = M.wt d
  project : ∀ u d, M.below u d = true → Q u → Q d
  additive : ∀ u d h x y, project u d h (x + y) = project u d h x + project u d h y
  onto : ∀ u d h t, ∃ x, project u d h x = t
  link : ∀ d, Q d → S → Prop
  link_dec : ∀ d x e, Decidable (link d x e)
  link_range : ∀ d x e, link d x e → invElt x ∧ M.covers d e
  link_up : ∀ d x, invElt x → ∃ e, ∀ f, link d x f ↔ e = f
  link_down : ∀ d e, M.covers d e → ∃ x, ∀ y, link d y e ↔ x = y
variable {M Q} (L : M.Quotients Q)
def Quotients.good (u v : S) : Nat := (L.space u).sum fun x => (L.space v).sum fun y => doubleZero (L.project u (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).1 x - L.project v (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).2 y)
variable [DecidableEq S]
end Model
end Dicyclic.Counts
end
section -- Groups
namespace Dicyclic.Inversion
open Lean.Grind
variable {A : Type} [IntModule A]
def mul (z : A) : A × Bool → A × Bool → A × Bool
  | (a, false), (b, i) => (a + b, i)
  | (a, true), (b, false) => (a - b, true)
  | (a, true), (b, true) => (a - b + z, false)
def inv (z : A) : A × Bool → A × Bool
  | (a, false) => (-a, false)
  | (a, true) => (a + z, true)
variable {z : A}
structure Sub (z : A) (H : A × Bool → Prop) : Prop where
  one : H (0, false)
  mul_mem : ∀ {a b}, H a → H b → H (mul z a b)
  inv_mem : ∀ {a}, H a → H (inv z a)
structure Base (U : A → Prop) : Prop where
  zero : U 0
  plus : ∀ {a b}, U a → U b → U (a + b)
  neg : ∀ {a}, U a → U (-a)
variable {U V : A → Prop} {H K : A × Bool → Prop} {x y : A}
theorem Base.minus (hU : Base U) {a b} (ha : U a) (hb : U b) : U (a - b) := by sorry
def trace (H : A × Bool → Prop) (a : A) : Prop := H (a, false)
def inner (U : A → Prop) : A × Bool → Prop
  | (a, false) => U a
  | (_, true) => False
def outer (U : A → Prop) (x : A) : A × Bool → Prop
  | (a, false) => U a
  | (a, true) => U (a - x)
theorem inner_sub (z : A) (hU : Base U) : Sub z (inner U) := by sorry
def SetProd (z : A) (H K : A × Bool → Prop) (g : A × Bool) : Prop := ∃ a b, H a ∧ K b ∧ mul z a b = g
def Permutes (z : A) (H K : A × Bool → Prop) : Prop := ∀ g, SetProd z H K g ↔ SetProd z K H g
def SumMem (U V : A → Prop) (d : A) : Prop := ∃ u v, U u ∧ V v ∧ u + v = d
def generated (z : A) (g w : A × Bool) : Prop := ∀ L, Sub z L → L g → L w
def Cyclic (z : A) (H : A × Bool → Prop) : Prop := ∃ g, H = generated z g
def squareSpan (z a : A) : Prop := a = 0 ∨ a = z
theorem squareSpan_base (hz : z + z = 0) : Base (squareSpan z) := by sorry
structure Projection (z : A) (B : Type) [IntModule B] where
  map : A → B
  surj : ∀ b, ∃ a, map a = b
  plus : ∀ a a', map (a + a') = map a + map a'
  kernel : ∀ a, map a = 0 ↔ squareSpan z a
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
theorem map_zero : p.map 0 = 0 := by sorry
theorem map_neg (a : A) : p.map (-a) = -p.map a := by sorry
def pre (S : B → Prop) (a : A) : Prop := S (p.map a)
def image (U : A → Prop) (b : B) : Prop := ∃ a, U a ∧ p.map a = b
theorem pre_base (hS : Base S) : Base (p.pre S) := by sorry
theorem image_base (hU : Base U) : Base (p.image U) := by sorry
def label (S : B → Prop) (b : B) : A × Bool → Prop
  | (a, false) => S (p.map a)
  | (a, true) => S (p.map a - b)
theorem label_eq_iff (hS : Base S) (b c : B) : p.label S b = p.label T c ↔ S = T ∧ S (b - c) := by sorry
def point (b : B) : A × Bool → Prop := p.label (fun t => t = 0) b
end Projection
namespace Base
theorem int_mem (hU : Base U) (n : Int) (hx : U x) : U (n • x) := by sorry
def congruence (hU : Base U) : Setoid A where
  r a b := U (a - b)
  iseqv := by
    constructor
    · intro a
      rw [AddCommGroup.sub_self]
      exact hU.zero
    · intro a b hab
      rw [← AddCommGroup.neg_sub]
      exact hU.neg hab
    · intro a b c hab hbc
      rw [show a - c = (a - b) + (b - c) by grind -abstractProof]
      exact hU.plus hab hbc
def Factor (hU : Base U) := Quotient hU.congruence
def coset (hU : Base U) (a : A) : hU.Factor := Quotient.mk hU.congruence a
def scale (hU : Base U) (n : Int) : hU.Factor → hU.Factor :=
  Quotient.lift (s := hU.congruence) (fun a => hU.coset (n • a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (n • a - n • b)
    rw [← IntModule.zsmul_sub]
    exact hU.int_mem n h)
instance factorModule (hU : Base U) : IntModule hU.Factor where
  zero := hU.coset 0
  add := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a + b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a + b - (a' + b'))
      rw [show a + b - (a' + b') = (a - a') + (b - b') by grind -abstractProof]
      exact hU.plus ha hb)
  neg := Quotient.lift (s := hU.congruence) (fun a => hU.coset (-a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (-a - -b)
    rw [show -a - -b = -(a - b) by grind -abstractProof]
    exact hU.neg h)
  sub := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a - b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a - b - (a' - b'))
      rw [show a - b - (a' - b') = (a - a') - (b - b') by grind -abstractProof]
      exact hU.minus ha hb)
  zsmul := ⟨hU.scale⟩
  nsmul := ⟨fun n => hU.scale n⟩
  add_zero a := Quotient.inductionOn a (fun x => congrArg hU.coset (AddCommMonoid.add_zero x))
  add_comm a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommMonoid.add_comm x y))
  add_assoc a b c := Quotient.inductionOn₃ a b c
    (fun x y t => congrArg hU.coset (AddCommMonoid.add_assoc x y t))
  neg_add_cancel a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (AddCommGroup.neg_add_cancel x))
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommGroup.sub_eq_add_neg x y))
  zero_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.zero_zsmul x))
  one_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.one_zsmul x))
  add_zsmul n m a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (IntModule.add_zsmul n m x))
  zsmul_natCast_eq_nsmul _ _ := rfl
theorem coset_eq_iff (hU : Base U) (a b : A) : hU.coset a = hU.coset b ↔ U (a - b) := by sorry
end Base
def canonical (hz : z + z = 0) : Projection z (squareSpan_base hz).Factor where
  map := (squareSpan_base hz).coset
  surj b := Quotient.inductionOn b (fun a => ⟨a, rfl⟩)
  plus _ _ := rfl
  kernel a := by
    change (squareSpan_base hz).coset a = (squareSpan_base hz).coset 0 ↔ squareSpan z a
    rw [Base.coset_eq_iff, show a - 0 = a by grind -abstractProof]
namespace Base
theorem join (hU : Base U) (hV : Base V) : Base (SumMem U V) := by sorry
theorem left_in (hV : Base V) (a : A) (ha : U a) : SumMem U V a := by sorry
theorem right_in (hU : Base U) (a : A) (ha : V a) : SumMem U V a := by sorry
theorem join_le_iff {D : A → Prop} (hU : Base U) (hV : Base V) (hD : Base D) : (∀ a, SumMem U V a → D a) ↔ (∀ a, U a → D a) ∧ (∀ a, V a → D a) := by sorry
def project (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) : hU.Factor → hV.Factor := Quotient.lift (s := hU.congruence) hV.coset (fun a b h => (hV.coset_eq_iff a b).mpr (le _ h))
theorem project_add (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (q r : hU.Factor) : hU.project hV le (q + r) = hU.project hV le q + hU.project hV le r := by sorry
theorem project_onto (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (t : hV.Factor) : ∃ q, hU.project hV le q = t := by sorry
end Base
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
def extLabel (hS : Base S) : hS.Factor → (A × Bool → Prop) := Quotient.lift (s := hS.congruence) (p.label S) (fun b c h => (p.label_eq_iff hS b c).mpr ⟨rfl, h⟩)
theorem extLabel_injective (hS : Base S) (q r : hS.Factor) : p.extLabel hS q = p.extLabel hS r ↔ q = r := by sorry
theorem extLabel_permutes_iff (hS : Base S) (hT : Base T) (q : hS.Factor) (r : hT.Factor) :
    Permutes z (p.extLabel hS q) (p.extLabel hT r) ↔
      let hD := hS.join hT
      let d := hS.project hD hT.left_in q - hT.project hD hS.right_in r
      d + d = 0 := by sorry
end Projection
namespace Lattice
open Dicyclic.Counts
open scoped Classical
variable {B T : Type} [IntModule B] [DecidableEq T]
abbrev Point (B : Type) [IntModule B] := {S : B → Prop // Base S}
abbrev Space (s : Point B) := s.property.Factor
noncomputable def ind (S : B → Prop) (a : B) := if S a then 1 else 0
def two (s : Point B) (q : Space s) (a : B) : Prop := squareSpan q (s.property.coset a)
structure Presentation (M : Model (Point B) T) where
  carrier : Domain B
  spaces : ∀ s : Point B, Domain (Space s)
  below : ∀ s t, M.below s t = true ↔ ∀ a, s.val a → t.val a
  order : ∀ s, M.order (M.tag s) = carrier.sum (ind s.val)
  index : ∀ s, (spaces s).card = M.wt s
def related (s : Point B) (q : Space s) (t : Point B) : Prop := Model.invElt q ∧ t.val = two s q
theorem up (s : Point B) (q : Space s) (hq : Model.invElt q) : ∃ t, ∀ f, related s q f ↔ t = f := by sorry
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
include D
theorem related_range (s : Point B) (q : Space s) (t : Point B) (h : related s q t) : Model.invElt q ∧ M.covers s t := by sorry
theorem down (s t : Point B) (ht : M.covers s t) : ∃ q, ∀ r, related s r t ↔ q = r := by sorry
noncomputable def quotients : M.Quotients Space where
  space := D.spaces
  cardinality := D.index
  project s t h := s.property.project t.property ((D.below _ _).mp h)
  additive s t h := s.property.project_add t.property ((D.below _ _).mp h)
  onto s t h := s.property.project_onto t.property ((D.below _ _).mp h)
  link := related
  link_dec _ _ _ := inferInstance
  link_range := D.related_range
  link_up := up
  link_down := D.down
variable (p : Projection z B)
end Presentation
abbrev Family (A : Type) := ((A × Bool → Prop) → Nat) → Nat
noncomputable def indicator (z : A) (H K : A × Bool → Prop) := if Permutes z H K then 1 else 0
noncomputable def pairs (z : A) (F : Family A) := F (fun H => F (indicator z H))
def combined (I O : Family A) : Family A := fun f => I f + O f
def inside {select : Point A → Prop} (I : Domain {s : Point A // select s}) : Family A := fun f => I.sum fun u => f (inner u.val.val)
structure Linear (O : Family A) (e : Nat) : Prop where
  plus : ∀ f g, O (fun K => f K + g K) = O f + O g
  const : ∀ n, O (fun _ => n) = e * n
variable {select : Point A → Prop} (I : Domain {s : Point A // select s})
variable (p : Projection z B)
def cyclicExt (L : Domain B) : Family A := fun f => L.sum (fun b => f (p.point b))
abbrev CyclicPoint (z : A) := {s : Point A // Cyclic z (inner s.val)}
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
def outside : Family A := fun f => M.points.sum fun s => (D.spaces s).sum fun q => f (p.extLabel s.property q)
def E (m : Model (Point B) T) := m.shapes.sum fun t => m.n (m.tag m.top) t * m.index t
end Presentation
def span (a t : A) : Prop := ∀ U, Base U → U a → U t
theorem inner_cyclic_iff (z : A) : Cyclic z (inner U) ↔ ∃ a, U = span a := by sorry
abbrev AllLabels (A B : Type) [IntModule A] [IntModule B] := Sum {_s : Point A // True} (Sigma (Space (B := B)))
abbrev CyclicLabels (z : A) (B : Type) := Sum (CyclicPoint z) B
def allGroup : AllLabels A B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr ⟨s, q⟩ => p.extLabel s.property q
def cyclicGroup : CyclicLabels z B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr b => p.point b
end Lattice
end Dicyclic.Inversion
end
section -- Flags
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Counts
open scoped Classical
variable {A : Type} [IntModule A]
def W (x : A) := x+x = 0
def dbl (H : A → Prop) (x : A) := ∃ y, H y ∧ y+y = x
def soc (H : A → Prop) (x : A) := H x ∧ W x
def meet (U V : A → Prop) (x : A) := U x ∧ V x
variable {H K U V T : A → Prop}
noncomputable def liftOf (H : A → Prop) (x : A) : A := if h : dbl H x then Classical.choose h else 0
def common (H K : A → Prop) := meet (dbl H) (dbl K)
def kernelSum (H K : A → Prop) := SumMem (soc H) (soc K)
noncomputable def diff (H K : A → Prop) (x : A) := liftOf H x - liftOf K x
structure LinearOn (S : A → Prop) (f : A → A) : Prop where
  target : ∀ {x}, S x → W (f x)
  plus : ∀ {x y}, S x → S y → f (x+y) = f x + f y
structure ModMap (S T : A → Prop) (p : A → A) : Prop where
  mem : ∀ {x}, S x → W (p x)
  add : ∀ {x y}, S x → S y → T (p x + p y - p (x+y))
def twist (f : A → A) (x : A) := x + f (x+x)
def move (f : A → A) (H : A → Prop) (x : A) := H (twist f x)
variable {f : A → A}
variable (four : ∀ x : A, W (x+x)) (l : LinearOn W f)
include four l in
theorem move_base (h : Base H) : Base (move f H) := by sorry
include four l in
theorem move_dbl (H : A → Prop) : dbl (move f H) = dbl H := by sorry
include l in
theorem move_soc (H : A → Prop) : soc (move f H) = soc H := by sorry
def realization (U V H : A → Prop) := Base H ∧ dbl H = U ∧ soc H = V
abbrev Fiber (U V : A → Prop) := { H // realization U V H }
def shift (four : ∀ x : A, W (x+x)) (l : LinearOn W f) (H : Fiber U V) : Fiber U V := ⟨move f H.val,move_base four l H.property.1, (move_dbl four l _).trans H.property.2.1,(move_soc l _).trans H.property.2.2⟩
variable {U' V' : A → Prop}
def realizes (K : Fiber U' V') (p : A → A) (H : Fiber U V) : Prop := ∀ x, meet U U' x → SumMem V V' (diff H.val K.val x - p x)
noncomputable def frequency (hs : Domain (Fiber U V)) (K : Fiber U' V') (p : A → A) := hs.sum (fun H => if realizes K p H then 1 else 0)
end Dicyclic.Flags
end
section -- GroupTypes
namespace Dicyclic.Types
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open scoped Classical
variable {X Y : Type}
theorem prune (l : List X) : ∃ r : List X, r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l := by sorry
noncomputable def enumerate (l : List X) (all : ∀ x, x ∈ l) : Domain X := ⟨Classical.choose (prune l), (Classical.choose_spec (prune l)).1, fun x => ((Classical.choose_spec (prune l)).2 x).mpr (all x)⟩
noncomputable def ontoDomain (d : Domain X) (f : X → Y) (hf : Function.Surjective f) :
    Domain Y :=
  enumerate (d.items.map f) (by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact List.mem_map.mpr ⟨x, d.complete x, rfl⟩)
noncomputable def restrict (d : Domain X) (p : X → Prop) : Domain {x // p x} :=
  enumerate (d.items.filterMap (fun x => if h : p x then some ⟨x, h⟩ else none)) (by
    rintro ⟨x, hx⟩
    exact List.mem_filterMap.mpr ⟨x, d.complete x, by simp [hx]⟩)
def masks : List X → List (X → Prop)
  | [] => [fun _ => False]
  | x :: l => masks l ++ (masks l).map (fun p y => y = x ∨ p y)
theorem masks_cover (p : X → Prop) (l : List X) : ∃ q ∈ masks l, ∀ x, q x ↔ p x ∧ x ∈ l := by sorry
noncomputable def predicates (d : Domain X) : Domain (X → Prop) :=
  enumerate (masks d.items) (by
    intro p
    obtain ⟨q, hq, he⟩ := masks_cover p d.items
    have e : q = p := funext fun x => propext ((he x).trans (and_iff_left (d.complete x)))
    rwa [← e])
noncomputable def quotientDomain (d : Domain X) (s : Setoid X) : Domain (Quotient s) := ontoDomain d (Quotient.mk s) Quotient.exists_rep
theorem positive (d : Domain X) (x : X) : 0 < d.card := by sorry
variable {B : Type} [IntModule B] {s t u : Point B}
structure Hom (s t : Point B) where
  map : B → B
  mem : ∀ a, s.val a → t.val (map a)
  plus : ∀ a b, s.val a → s.val b → map (a+b) = map a + map b
structure Iso (s t : Point B) where
  f : Hom s t
  g : Hom t s
  left : ∀ a, s.val a → g.map (f.map a) = a
  right : ∀ a, t.val a → f.map (g.map a) = a
namespace Hom
def identity (s : Point B) : Hom s s := ⟨id, fun _ h => h, fun _ _ _ _ => rfl⟩
def thenMap (f : Hom s t) (g : Hom t u) : Hom s u where
  map := g.map ∘ f.map
  mem a ha := g.mem _ (f.mem a ha)
  plus a b ha hb := by
    simp only [Function.comp_apply, f.plus a b ha hb, g.plus _ _ (f.mem a ha) (f.mem b hb)]
theorem zero (f : Hom s t) : f.map 0 = 0 := by sorry
theorem neg (f : Hom s t) (a : B) (ha : s.val a) : f.map (-a) = -f.map a := by sorry
def image (f : Hom s t) (u : Point B) (le : ∀ a, u.val a → s.val a) : Point B :=
  ⟨fun b => ∃ a, u.val a ∧ f.map a = b, by
    constructor
    · exact ⟨0, u.property.zero, f.zero⟩
    · rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a+b, u.property.plus ha hb, f.plus _ _ (le _ ha) (le _ hb)⟩
    · rintro x ⟨a, ha, rfl⟩
      exact ⟨-a, u.property.neg ha, f.neg a (le _ ha)⟩⟩
theorem image_le (f : Hom s t) (u : Point B) (le : ∀ a, u.val a → s.val a) : ∀ a, (f.image u le).val a → t.val a := by sorry
end Hom
namespace Iso
def identity (s : Point B) : Iso s s := ⟨.identity s, .identity s, fun _ _ => rfl, fun _ _ => rfl⟩
def symm (e : Iso s t) : Iso t s := ⟨e.g, e.f, e.right, e.left⟩
def trans (e : Iso s t) (r : Iso t u) : Iso s u where
  f := e.f.thenMap r.f
  g := r.g.thenMap e.g
  left a ha := by
    change e.g.map (r.g.map (r.f.map (e.f.map a))) = a
    rw [r.left _ (e.f.mem a ha), e.left a ha]
  right a ha := by
    change r.f.map (e.f.map (e.g.map (r.g.map a))) = a
    rw [e.right _ (r.g.mem a ha), r.right a ha]
def restrict (e : Iso s t) (u : Point B) (le : ∀ a, u.val a → s.val a) :
    Iso u (e.f.image u le) where
  f := ⟨e.f.map, fun a ha => ⟨a, ha, rfl⟩, fun a b ha hb => e.f.plus a b (le _ ha) (le _ hb)⟩
  g := ⟨e.g.map, by
    rintro _ ⟨a, ha, rfl⟩
    rwa [e.left _ (le _ ha)],
    fun a b ha hb => e.g.plus a b (e.f.image_le u le _ ha) (e.f.image_le u le _ hb)⟩
  left a ha := e.left _ (le _ ha)
  right a ha := e.right _ (e.f.image_le u le _ ha)
theorem order_eq (e : Iso s t) (d : Domain B) : d.sum (ind s.val) = d.sum (ind t.val) := by sorry
end Iso
noncomputable def points (d : Domain B) : Domain (Point B) := restrict (predicates d) Base
noncomputable def spaces (d : Domain B) (s : Point B) : Domain (Space s) := quotientDomain d s.property.congruence
theorem order_strict (d : Domain B) (s t : Point B) (le : ∀ a, s.val a → t.val a) (ne : s ≠ t) : d.sum (ind s.val) < d.sum (ind t.val) := by sorry
def isomorphism (B : Type) [IntModule B] : Setoid (Point B) where
  r s t := Nonempty (Iso s t)
  iseqv :=
    ⟨fun s => ⟨Iso.identity s⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨r⟩ => ⟨e.trans r⟩⟩
abbrev Shape (B : Type) [IntModule B] := Quotient (isomorphism B)
def tag (s : Point B) : Shape B := Quotient.mk _ s
noncomputable def rep (r : Shape B) : Point B := Classical.choose (Quotient.exists_rep r)
theorem rep_tag (r : Shape B) : tag (rep r) = r := by sorry
noncomputable def order (d : Domain B) : Shape B → Nat := Quotient.lift (s := isomorphism B) (fun s => d.sum (ind s.val)) (fun _ _ ⟨e⟩ => e.order_eq d)
theorem order_tag (d : Domain B) (s : Point B) : order d (tag s) = d.sum (ind s.val) := by sorry
noncomputable def index (d : Domain B) (r : Shape B) := d.card / order d r
theorem index_tag (d : Domain B) (s : Point B) : index d (tag s) = (spaces d s).card := by sorry
noncomputable def below (s t : Point B) : Bool := decide (∀ a, s.val a → t.val a)
theorem below_iff (s t : Point B) : below s t = true ↔ ∀ a, s.val a → t.val a := by sorry
theorem index_divides (d : Domain B) (s t : Point B) (le : below s t = true) : index d (tag t) ∣ index d (tag s) := by sorry
def mapsTo (e : Iso s t) (r : Shape B) (u v : Point B) : Prop := tag u = r ∧ ∃ h : ∀ a, u.val a → s.val a, e.f.image u h = v
theorem homogeneous (ps : Domain (Point B)) (s t : Point B) (ht : tag s = tag t) (r : Shape B) : ps.count tag (fun u => below u s) r = ps.count tag (fun u => below u t) r := by sorry
def top (B : Type) [IntModule B] : Point B := ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩
def join (s t : Point B) : Point B := ⟨SumMem s.val t.val, s.property.join t.property⟩
noncomputable def model (d : Domain B) : Model (Point B) (Shape B) where
  points := points d
  shapes := quotientDomain (points d) (isomorphism B)
  tag := tag
  rep := rep
  rep_tag := rep_tag
  below := below
  top := top B
  below_top s := (below_iff _ _).mpr fun _ _ => trivial
  refl s := (below_iff _ _).mpr fun _ h => h
  join := join
  join_le s t u := by
    rw [below_iff, below_iff, below_iff]
    exact s.property.join_le_iff t.property u.property
  order := order d
  strict s t h := order_strict d s t ((below_iff _ _).mp h)
  homogeneous := homogeneous (points d)
  index := index d
  positive := by
    intro r
    obtain ⟨s, rfl⟩ := Quotient.exists_rep r
    exact (index_tag d s).symm ▸ positive (spaces d s) 0
  divides := index_divides d
noncomputable def presentation (d : Domain B) : Presentation (model d) where
  carrier := d
  spaces := spaces d
  below := below_iff
  order := order_tag d
  index s := (index_tag d s).symm
variable {A : Type} [IntModule A] {z : A}
noncomputable def allInternal (d : Domain A) := restrict (points d) (fun _ => True)
noncomputable def cyclicInternal (d : Domain A) (z : A) := restrict (points d) (fun s => Cyclic z (inner s.val))
noncomputable def baseQuotient (d : Domain A) (hz : z + z = 0) : Domain (squareSpan_base hz).Factor := quotientDomain d (squareSpan_base hz).congruence
instance prodModule [IntModule X] [IntModule Y] : IntModule (X × Y) where
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  sub a b := (a.1 - b.1, a.2 - b.2)
  nsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  zsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  add_zero _ := Prod.ext (AddCommMonoid.add_zero _) (AddCommMonoid.add_zero _)
  add_comm _ _ := Prod.ext (AddCommMonoid.add_comm _ _) (AddCommMonoid.add_comm _ _)
  add_assoc _ _ _ := Prod.ext (AddCommMonoid.add_assoc _ _ _) (AddCommMonoid.add_assoc _ _ _)
  neg_add_cancel _ := Prod.ext (AddCommGroup.neg_add_cancel _) (AddCommGroup.neg_add_cancel _)
  sub_eq_add_neg _ _ := Prod.ext (AddCommGroup.sub_eq_add_neg _ _) (AddCommGroup.sub_eq_add_neg _ _)
  zero_zsmul _ := Prod.ext (IntModule.zero_zsmul _) (IntModule.zero_zsmul _)
  one_zsmul _ := Prod.ext (IntModule.one_zsmul _) (IntModule.one_zsmul _)
  add_zsmul _ _ _ := Prod.ext (IntModule.add_zsmul _ _ _) (IntModule.add_zsmul _ _ _)
  zsmul_natCast_eq_nsmul _ _ := Prod.ext (IntModule.zsmul_natCast_eq_nsmul _ _)
    (IntModule.zsmul_natCast_eq_nsmul _ _)
instance piModule {ι : Type} {W : ι → Type} [∀ i, IntModule (W i)] :
    IntModule (∀ i, W i) where
  zero _ := 0
  add a b i := a i + b i
  neg a i := -a i
  sub a b i := a i - b i
  nsmul := ⟨fun n a i => n • a i⟩
  zsmul := ⟨fun n a i => n • a i⟩
  add_zero _ := funext fun _ => AddCommMonoid.add_zero _
  add_comm _ _ := funext fun _ => AddCommMonoid.add_comm _ _
  add_assoc _ _ _ := funext fun _ => AddCommMonoid.add_assoc _ _ _
  neg_add_cancel _ := funext fun _ => AddCommGroup.neg_add_cancel _
  sub_eq_add_neg _ _ := funext fun _ => AddCommGroup.sub_eq_add_neg _ _
  zero_zsmul _ := funext fun _ => IntModule.zero_zsmul _
  one_zsmul _ := funext fun _ => IntModule.one_zsmul _
  add_zsmul _ _ _ := funext fun _ => IntModule.add_zsmul _ _ _
  zsmul_natCast_eq_nsmul _ _ := funext fun _ => IntModule.zsmul_natCast_eq_nsmul _ _
def cyclicDomain (n : Nat) : Domain (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
noncomputable def prodDomain (d : Domain X) (e : Domain Y) : Domain (X × Y) :=
  enumerate (d.items.flatMap (fun x => e.items.map (fun y => (x,y)))) (by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, d.complete _, List.mem_map.mpr ⟨y, e.complete _, rfl⟩⟩)
theorem finite_add {n : Nat} [NeZero n] {a : A} (h : n • a = 0) (x y : Fin n) : (x+y).val • a = x.val • a + y.val • a := by sorry
variable {k : Nat} [NeZero k]
def half (k : Nat) [NeZero k] : Fin (2*k) := Fin.ofNat (2*k) k
theorem half_val (k : Nat) [NeZero k] : (half k).val = k := by sorry
omit [NeZero k] in
theorem scalar_half {a : A} (h : a+a=0) {b : A} (he : k • b = a) : (2*k) • b = 0 := by sorry
def shear (k : Nat) [NeZero k] (b : A) (x : A × Fin (2*k)) : A × Fin (2*k) := (x.1 - x.2.val • b, x.2)
theorem shear_add {b : A} (h : (2*k) • b = 0) (x y : A × Fin (2*k)) : shear k b (x+y) = shear k b x + shear k b y := by sorry
def halve (a : Fin (2*k)) := Fin.ofNat k a.val
theorem halve_zero (a : Fin (2*k)) : halve a = 0 ↔ a = 0 ∨ a = half k := by sorry
theorem halve_add (a b : Fin (2*k)) : halve (a+b) = halve a + halve b := by sorry
theorem halve_onto (a : Fin k) : ∃ b : Fin (2*k), halve b = a := by sorry
def reduced {a b : A} (h : a+a=0) (he : k • b = a) :
    Projection (a, half k) (A × Fin k) where
  map x := (x.1 - x.2.val • b, halve x.2)
  plus x y := Prod.ext (congrArg (@Prod.fst A (Fin (2*k))) (shear_add (scalar_half h he) x y))
    (halve_add x.2 y.2)
  surj := by
    rintro ⟨x, j⟩
    obtain ⟨i, rfl⟩ := halve_onto j
    exact ⟨(x + i.val • b, i), Prod.ext AddCommGroup.add_sub_cancel rfl⟩
  kernel := by
    rintro ⟨x, j⟩
    change (x - j.val • b, halve j) = (0,0) ↔
      (x, j) = (0,0) ∨ (x, j) = (a, half k)
    simp only [Prod.mk.injEq, halve_zero, AddCommGroup.sub_eq_zero_iff]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · exact .inl ⟨by rw [hx, Fin.val_zero, NatModule.zero_nsmul], rfl⟩
      · exact .inr ⟨by rw [hx, half_val, he], rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by rw [Fin.val_zero, NatModule.zero_nsmul], .inl rfl⟩
      · exact ⟨by rw [half_val, he], .inr rfl⟩
theorem shortest_root {ι : Type} (e : ι → Nat) (j : Nat) (x : ∀ i, Fin (2*2^(e i))) (hx : x+x=0) (hs : ∀ i, x i ≠ 0 → j ≤ e i) : ∃ b, (2^j) • b = x := by sorry
noncomputable def shortest {ι : Type} (e : ι → Nat) (j : Nat) (x : ∀ i, Fin (2*2^(e i))) (hx : x+x=0) (hs : ∀ i, x i ≠ 0 → j ≤ e i) (R : Type) [IntModule R] : Projection (((0 : R), x), half (2^j)) ((R × (∀ i, Fin (2*2^(e i)))) × Fin (2^j)) := reduced (Prod.ext (AddCommMonoid.zero_add _) hx) (b := ((0 : R), Classical.choose (shortest_root e j x hx hs))) (Prod.ext (NatModule.nsmul_zero _) (Classical.choose_spec (shortest_root e j x hx hs)))
namespace TwoFactors
def long (k : Nat) [NeZero k] :
    Projection ((0 : Fin 2), half k) (Fin 2 × Fin k) where
  map x := (x.1, halve x.2)
  surj := by
    rintro ⟨u, v⟩
    obtain ⟨w, hw⟩ := halve_onto v
    exact ⟨(u,w), Prod.ext rfl hw⟩
  plus x y := Prod.ext rfl (halve_add x.2 y.2)
  kernel := by
    rintro ⟨x, j⟩
    change (x, halve j) = (0,0) ↔ (x,j) = (0,0) ∨ (x,j) = (0,half k)
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, halve_zero]
    exact and_or_left
theorem bit (u : Fin 2) : u = 0 ∨ u = 1 := by sorry
def short (a : A) (h : a+a=0) : Projection ((1 : Fin 2),a) A where
  map x := x.2 - x.1.val • a
  surj x := ⟨(0,x), by
    change x - (0 : Fin 2).val • a = x
    rw [Fin.val_zero, NatModule.zero_nsmul]
    grind -abstractProof⟩
  plus := by
    rintro ⟨x, u⟩ ⟨y, v⟩
    have hh : 2 • a = 0 := by rw [NatModule.add_one_nsmul, NatModule.one_nsmul, h]
    change u + v - (x+y).val • a = (u - x.val • a) + (v - y.val • a)
    rw [finite_add hh]
    grind -abstractProof
  kernel := by
    rintro ⟨x, u⟩
    change u - x.val • a = 0 ↔ (x,u) = (0,0) ∨ (x,u) = (1,a)
    rcases bit x with rfl | rfl
    · simp [AddCommGroup.sub_eq_zero_iff, NatModule.zero_nsmul]
    · simp [AddCommGroup.sub_eq_zero_iff, NatModule.one_nsmul]
def toggle (a : A) (x : Fin 2 × A) : Fin 2 × A := (x.1, x.2 - x.1.val • a)
theorem toggle_iso (a : A) (h : a+a=0) : Function.Injective (toggle a) ∧ Function.Surjective (toggle a) ∧ (∀ x y, toggle a (x+y) = toggle a x + toggle a y) ∧ toggle a (1,a) = (1,0) := by sorry
def ab (k : Nat) [NeZero k] : Fin 2 × Fin (2*k) := (1,1)
def diag (k : Nat) [NeZero k] (i : Nat) : Fin 2 × Fin k := (Fin.ofNat 2 i, Fin.ofNat k i)
end TwoFactors
end Dicyclic.Types
end
section -- PSOS
namespace Dicyclic.PSOS
def rows (n d a : Nat) : Prop := a ∣ 4*n ∧ a ∣ 4*n ∧ n/d*a ∣ 4*n
def allRows (n : Nat) (a : Nat → Nat) : Prop := ∀ d, d ∣ n → rows n d (a d)
def lines (p : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => 1 + p * lines p r
def passes (order : Nat) (count : Nat → Nat) := ∀ q, 0 < count q → count q ∣ order
structure Histogram (n : Nat) (a count : Nat → Nat) : Prop where
  positive : ∀ d, d ∣ n → 0 < a d
  row₁ : ∀ d, d ∣ n → count d = a d
  row₂ : ∀ d, d ∣ n → count (2*d) = a d
  row₄ : ∀ d, d ∣ n → count (4*d) = n/d*a d
  support : ∀ q, 0 < count q → ∃ d, d ∣ n ∧ (q = d ∨ q = 2*d ∨ q = 4*d)
variable {n : Nat} {a count : Nat → Nat}
end Dicyclic.PSOS
end
section -- OrderTypes
namespace Dicyclic.OrderTypes
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.PSOS
open scoped Classical
noncomputable section
variable {X Y : Type}
def sz (d : Domain X) (p : X → Prop) : Nat := d.sum (ind p)
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
def size (D : Domain A) (s : Point A) := sz D s.val
def k (D : Domain A) (q : Nat) := sz (points D) (fun s => size D s = q)
def doubleDom (D : Domain A) : Domain (A × Bool) :=
  enumerate ((D.items.map (fun x => (x, false))) ++ (D.items.map (fun x => (x, true)))) (by
    rintro ⟨x, b⟩
    cases b <;> simp [D.complete x])
def groups (D : Domain A) (z : A) := restrict (predicates (doubleDom D)) (Sub z)
def order (D : Domain A) (H : A × Bool → Prop) := sz D (fun x => H (x,false)) + sz D (fun x => H (x,true))
def counts (D : Domain A) (z : A) (q : Nat) := sz (groups D z) (fun H => order D H.val = q)
def flag (p : Prop) : Nat := if p then 1 else 0
def finDom (n : Nat) : Domain (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
def top (A : Type) [IntModule A] : Point A := ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩
def bot (A : Type) [IntModule A] : Point A :=
  ⟨fun x => x = 0, ⟨rfl, by rintro a b rfl rfl; grind -abstractProof, by rintro a rfl; grind -abstractProof⟩⟩
def IsOrd (x : A) (m : Nat) := 0 < m ∧ ∀ t : Nat, t • x = 0 ↔ m ∣ t
theorem has_order (D : Domain A) (x : A) : ∃ m : Nat, IsOrd x m := by sorry
variable {x : A} {m : Nat}
def cyc (x y : A) := ∃ i : Nat, i • x = y
theorem IsOrd.cyclic (h : IsOrd x m) : Base (cyc x) := by sorry
def cycPt (D : Domain A) (x : A) : Point A := ⟨cyc x, (has_order D x).elim (fun _ h => h.cyclic)⟩
def pull (s : Point A) (u : Point (Space s)) : Point A := ⟨fun x => u.val (s.property.coset x), ⟨u.property.zero, fun hx hy => u.property.plus hx hy, fun hx => u.property.neg hx⟩⟩
def Prime (p : Nat) := 1 < p ∧ ∀ a, a ∣ p → a = 1 ∨ a = p
def oddPre (E : Domain B) (p : Projection z B) (s : Point B) : Point A :=
  ⟨fun x => s.val (p.map x) ∧ E.card • x = 0, by
    constructor
    · exact ⟨by rw [p.map_zero]; exact s.property.zero,NatModule.nsmul_zero _⟩
    · rintro x y ⟨hx,hx0⟩ ⟨hy,hy0⟩
      rw [p.plus, NatModule.nsmul_add, hx0, hy0, AddCommMonoid.add_zero]
      exact ⟨s.property.plus hx hy,rfl⟩
    · rintro x ⟨hx,hx0⟩
      rw [p.map_neg]
      refine ⟨s.property.neg hx,?_⟩
      have e := NatModule.nsmul_add E.card (-x) x
      rw [AddCommGroup.neg_add_cancel,hx0,AddCommMonoid.add_zero,NatModule.nsmul_zero] at e
      exact e.symm⟩
def img (p : Projection z B) (s : Point A) : Point B := ⟨_,p.image_base s.property⟩
def prept (p : Projection z B) (s : Point B) : Point A := ⟨_,p.pre_base s.property⟩
def torsion (A : Type) [IntModule A] (q : Nat) : Point A :=
  ⟨fun x => q • x = 0, by
    constructor
    · exact NatModule.nsmul_zero _
    · intro x y hx hy
      rw [NatModule.nsmul_add, hx, hy, AddCommMonoid.add_zero]
    · intro x hx
      have e := NatModule.nsmul_add q (-x) x
      rw [AddCommGroup.neg_add_cancel,hx,AddCommMonoid.add_zero,NatModule.nsmul_zero] at e
      exact e.symm⟩
def tor (D : Domain A) (q : Nat) := size D (torsion A q)
def localTest (D : Domain A) := ∀ d, d ∣ D.card → k D d ∣ 4*d
def Maximal (x : A) (m : Nat) : Prop := IsOrd x m ∧ ∀ y : A, m • y = 0
def meet (s t : Point A) : Point A := ⟨fun a => s.val a ∧ t.val a, ⟨⟨s.property.zero,t.property.zero⟩,fun a b => ⟨s.property.plus a.1 b.1, t.property.plus a.2 b.2⟩,fun a => ⟨s.property.neg a.1,t.property.neg a.2⟩⟩⟩
def push (s t : Point A) : Point (Space s) :=
  ⟨fun q => ∃ a, t.val a ∧ s.property.coset a = q, by
    constructor
    · exact ⟨0,t.property.zero,rfl⟩
    · rintro q r ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a+b,t.property.plus ha hb,rfl⟩
    · rintro q ⟨a,ha,rfl⟩
      exact ⟨-a,t.property.neg ha,rfl⟩⟩
def cyclicOrIndexThree (D : Domain A) := (∃ x : A, IsOrd x D.card) ∨ ∃ (x : A) (m : Nat), D.card = 3*m ∧ 3 ∣ m ∧ IsOrd x m
def cyclicModel (A : Type) [IntModule A] (n : Nat) : Prop := ∃ f : Fin n → A, Function.Injective f ∧ Function.Surjective f ∧ ∀ x y : Fin n, f (x+y) = f x + f y
def productModel (A : Type) [IntModule A] (n : Nat) : Prop := ∃ f : Fin 3 × Fin n → A, Function.Injective f ∧ Function.Surjective f ∧ ∀ x y : Fin 3 × Fin n, f (x.1+y.1,x.2+y.2) = f x + f y
end
end Dicyclic.OrderTypes
end
section -- FlagCount
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {H U V S : A → Prop} {x z : A}
def adjoin (S : A → Prop) (z : A) (x : A) := S x ∨ S (x-z)
def cut (S H : A → Prop) (x : A) := H x ∧ S (x+x)
def lifts (d : Domain A) (U V : A → Prop) := sz (predicates d) (realization U V)
def gauss (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => gauss (n-1) k * (2^n-1) / (2^(k+1)-1)
termination_by k => k
def subs (d : Domain A) (S T : A → Prop) (size : Nat) (U : A → Prop) := Base U ∧ (∀ x, S x → U x) ∧ (∀ x, U x → T x) ∧ sz d U = size
def classAt (d : Domain A) (E : A → Prop) (b c : Nat) (H : A → Prop) := Base H ∧ (∀ x, E x → H x) ∧ sz d (dbl H) = 2^b ∧ sz d (soc H) = 2^c
def weight (d : Domain A) (E : A → Prop) (b c : Nat) := (predicates d).sum (fun H => if classAt d E b c H then d.card / sz d H else 0)
def favorable (d : Domain A) (T : A → Prop) := d.sum (fun y => sz d (fun x => T ((x-y)+(x-y))))
end
end Dicyclic.Flags
end
section -- LiftRestricted
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {H U V S : A → Prop} {x z : A}
def rangeTwo (x : A) := dbl (fun _ => True) x
end
end Dicyclic.Flags
end
section -- CyclicLimits
namespace Dicyclic.CyclicLimits
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes
open scoped Classical
noncomputable section
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
def ExpFour (A : Type) [IntModule A] := ∀ a : A, (4 : Nat) • a = 0
theorem span_eq (D : Domain A) (x : A) : cyc x = span x := by sorry
def gen (D : Domain A) (z x : A) : CyclicPoint z := ⟨cycPt D x, (inner_cyclic_iff z).mpr ⟨x,span_eq D x⟩⟩
variable {j n m : Nat}
def consFin (x : A × (Fin j → A)) : Fin (j+1) → A := Fin.cases x.1 x.2
omit [IntModule A] in
theorem cons_surj : Function.Surjective (consFin (A := A) (j := j)) := by sorry
def vectors (D : Domain A) : (j : Nat) → Domain (Fin j → A)
  | 0 => ⟨[0], by simp, fun f => List.mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩
  | j+1 => ontoDomain (prodDomain D (vectors D j)) consFin cons_surj
abbrev Coordinates (n m : Nat) := (Fin n → Fin 4) × (Fin m → Fin 2)
def OfType (B : Type) [IntModule B] (n m : Nat) := ∃ f : Coordinates n m → B, Function.Injective f ∧ Function.Surjective f ∧ ∀ a b, f (a+b) = f a + f b
def family (D : Domain A) (E : Domain B) (p : Projection z B) := combined (inside (cyclicInternal D z)) (cyclicExt p E)
def degree (D : Domain A) (E : Domain B) (p : Projection z B) : Rat := (pairs z (family D E p) : Rat) / ((family D E p (fun _ => 1))^2 : Nat)
def target (z : A) : Rat := if z=0 then 5/9 else 3/4
end
end Dicyclic.CyclicLimits
end
section -- InternalBounds
namespace Dicyclic.InternalBounds
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types Dicyclic.Flags Dicyclic.CyclicLimits
open scoped Classical
noncomputable section
variable {n m r b c : Nat}
def totalTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => totalTo f n + f (n+1)
def center (n : Nat) := n^2/4
def arc (n i : Nat) := 2^(i*(n-i))
variable {A B : Type} [IntModule A] [IntModule B]
structure Ranks (d : Domain A) (r n : Nat) : Prop where
  four : ∀ x : A, W (x+x)
  first : sz d W = 2^r
  second : sz d rangeTwo = 2^n
variable {d : Domain A}
def mass (k : Nat) (d : Domain A) := (predicates d).sum (fun H => if Base H then (d.card / sz d H)^k else 0)
def cell (k : Nat) (d : Domain A) (b c : Nat) := (predicates d).sum (fun H => if classAt d (fun x => x=0) b c H then (d.card / sz d H)^k else 0)
def bump (k n i : Nat) := 2^((i+k)*(n-i))
variable {z : A}
def baseFirst (z : A) (r : Nat) := if z=0 then r else if rangeTwo z then r else r+1
def baseSecond (z : A) (n : Nat) := if z=0 then n else if rangeTwo z then n+1 else n
def scale (n r : Nat) := 2^(center n + center r)
def pairProbability (z : A) (F : Family A) : Rat := (pairs z F : Rat) / ((F (fun _ => 1) ^ 2 : Nat) : Rat)
def internalFraction (d : Domain A) (e : Domain B) : Rat :=
  let a := (allInternal d).card
  let E := Presentation.E (model e)
  ((a^2+2*a*E : Nat) : Rat) / (((a+E)^2 : Nat) : Rat)
end
end Dicyclic.InternalBounds
end
section -- Cover
namespace Dicyclic.Cover
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.CyclicLimits
open Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {A B C : Type} [IntModule A] [IntModule B] [IntModule C] {z : A}
variable {r n m i b c : Nat}
abbrev Free (r : Nat) := Fin r → Fin 4
def freeDomain (r : Nat) := vectors (finDom 4) r
theorem free_four (x : Free r) : W (x+x) := by sorry
theorem free_onto (x : Free r) (hx : W x) : ∃ y, y+y=x := by sorry
theorem free_W (D : Domain (Free r)) : sz D W = 2^r := by sorry
theorem free_card (D : Domain (Free r)) : D.card = 2^(r+r) := by sorry
def residue (a : Fin 4) := Fin.ofNat 2 a.val
def reduce (n m : Nat) (v : Free (n+m)) : Coordinates n m := (fun i => v (i.castAdd m), fun j => residue (v (j.natAdd n)))
theorem reduce_onto (n m : Nat) : Function.Surjective (reduce n m) := by sorry
theorem reduce_add (x y : Free (n+m)) : reduce n m (x+y) = reduce n m x+reduce n m y := by sorry
structure Onto (A B : Type) [IntModule A] [IntModule B] where
  map : A → B
  adds : ∀ a b, map (a+b) = map a + map b
  surj : Function.Surjective map
namespace Onto
variable (q : Onto A B)
theorem zero : q.map 0 = 0 := by sorry
theorem neg (x : A) : q.map (-x) = -q.map x := by sorry
theorem sub (x y : A) : q.map (x-y) = q.map x - q.map y := by sorry
def andThen (p : Onto B C) : Onto A C where
  map x := p.map (q.map x)
  adds x y := by rw [q.adds,p.adds]
  surj c := by
    obtain ⟨b,rfl⟩ := p.surj c
    obtain ⟨a,rfl⟩ := q.surj b
    exact ⟨a,rfl⟩
def kernel : Point A :=
  ⟨fun x => q.map x = 0,⟨q.zero,by
    intro a b ha hb
    rw [q.adds,ha,hb,AddCommMonoid.zero_add],by
    intro a ha
    rw [q.neg,ha,AddCommGroup.neg_zero]⟩⟩
def pull (s : Point B) : Point A :=
  ⟨fun a => s.val (q.map a),⟨by rw [q.zero]; exact s.property.zero,by
    intro a b ha hb
    rw [q.adds]
    exact s.property.plus ha hb,by
    intro a ha
    rw [q.neg]
    exact s.property.neg ha⟩⟩
def push (s : Point A) : Point B :=
  ⟨fun b => ∃ a, s.val a ∧ q.map a = b,⟨⟨0,s.property.zero,q.zero⟩,by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,s.property.plus ha hb,q.adds ..⟩,by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨-a,s.property.neg ha,q.neg _⟩⟩⟩
def over (s : Point A) := ∀ a, q.kernel.val a → s.val a
theorem pull_over (s : Point B) : q.over (q.pull s) := by sorry
theorem push_pull (s : Point B) : q.push (q.pull s) = s := by sorry
theorem pull_push {s : Point A} (hs : q.over s) : q.pull (q.push s) = s := by sorry
theorem pull_inj : Function.Injective q.pull := by sorry
theorem pull_sum (s t : Point B) (a : A) : SumMem (q.pull s).val (q.pull t).val a ↔ SumMem s.val t.val (q.map a) := by sorry
theorem pull_join (s t : Point B) : Types.join (q.pull s) (q.pull t) = q.pull (Types.join s t) := by sorry
def cosets (s : Point B) : Space (q.pull s) → Space s :=
  Quotient.lift (s := (q.pull s).property.congruence) (fun x => s.property.coset (q.map x))
    (by
      intro x y h
      apply (s.property.coset_eq_iff _ _).mpr
      rw [← q.sub]
      exact h)
theorem cosets_inj (s : Point B) : Function.Injective (q.cosets s) := by sorry
theorem cosets_onto (s : Point B) : Function.Surjective (q.cosets s) := by sorry
theorem index_eq (D : Domain A) (E : Domain B) (s : Point B) : (spaces D (q.pull s)).card = (spaces E s).card := by sorry
theorem kernel_size (D : Domain A) (E : Domain B) : D.card = size D q.kernel * E.card := by sorry
end Onto
def squareMap (p : Projection z B) : Onto A B := ⟨p.map,p.plus,p.surj⟩
theorem square_over (p : Projection z B) (s : Point A) : (squareMap p).over s ↔ s.val z := by sorry
def naturalCover (n m : Nat) : Onto (Free (n+m)) (Coordinates n m) := ⟨reduce n m,reduce_add,reduce_onto n m⟩
def E0 (n m : Nat) := (naturalCover n m).kernel
theorem kernel_coordinates (x : Free (n+m)) : (E0 n m).val x ↔ (∀ i : Fin n, x (i.castAdd m)=0) ∧ (∀ j : Fin m, residue (x (j.natAdd n))=0) := by sorry
theorem kernel_in_W (x : Free (n+m)) (hx : (E0 n m).val x) : W x := by sorry
def projection (h : OfType B n m) : Onto (Free (n+m)) B := (naturalCover n m).andThen ⟨h.choose,h.choose_spec.2.2,h.choose_spec.2.1⟩
theorem kernel (h : OfType B n m) : (projection h).kernel = E0 n m := by sorry
theorem kernel_dim (D : Domain (Free (n+m))) : size D (E0 n m) = 2^m := by sorry
theorem lifted_over (h : OfType B n m) (s : Point (Free (n+m))) : (projection h).over s ↔ ∀ x, (E0 n m).val x → s.val x := by sorry
def toFree (p : Projection z B) (h : OfType B n m) (s : Point A) := (projection h).pull ((squareMap p).push s)
def toBase (p : Projection z B) (h : OfType B n m) (s : Point (Free (n+m))) := (squareMap p).pull ((projection h).push s)
theorem original_lift (p : Projection z B) (h : OfType B n m) (s : Point A) (hs : s.val z) : (∀ x, (E0 n m).val x → (toFree p h s).val x) ∧ toBase p h (toFree p h s) = s := by sorry
theorem lift_original (p : Projection z B) (h : OfType B n m) (s : Point (Free (n+m))) (hs : ∀ x, (E0 n m).val x → s.val x) : (toBase p h s).val z ∧ toFree p h (toBase p h s) = s := by sorry
theorem index_preserved (p : Projection z B) (h : OfType B n m) (D : Domain A) (E : Domain B) (F : Domain (Free (n+m))) (s : Point A) (hs : s.val z) : (spaces D s).card = (spaces F (toFree p h s)).card := by sorry
theorem outer_test (p : Projection z B) (h : OfType B n m) (s t : Point A) (hs : s.val z) (ht : t.val z) (a b : A) (x y : Free (n+m)) (ha : (projection h).map x = p.map a) (hb : (projection h).map y = p.map b) : Permutes z (outer s.val a) (outer t.val b) ↔ SumMem (toFree p h s).val (toFree p h t).val ((x-y)+(x-y)) := by sorry
theorem label_test (p : Projection z B) (h : OfType B n m) (s t : Point B) (x y : Free (n+m)) : Permutes z (p.label s.val ((projection h).map x)) (p.label t.val ((projection h).map y)) ↔ SumMem ((projection h).pull s).val ((projection h).pull t).val ((x-y)+(x-y)) := by sorry
def liftedBase (p : Projection z B) (h : OfType B n m) (H : A × Bool → Prop) (x : Free (n+m)) := p.image (trace H) ((projection h).map x)
theorem liftedBase_ext (p : Projection z B) (h : OfType B n m) (s : Point B) (q : Space s) : liftedBase p h (p.extLabel s.property q) = ((projection h).pull s).val := by sorry
def allowed (K : Point A) (H : A → Prop) := Base H ∧ ∀ a, K.val a → H a
theorem reindex (q : Onto A B) (D : Domain A) (E : Domain B) (f : (A → Prop) → Nat) : (points E).sum (fun s => (spaces E s).card * f (q.pull s).val) = (predicates D).sum (fun H => if allowed q.kernel H then D.card / sz D H * f H else 0) := by sorry
theorem external_cover (p : Projection z B) (h : OfType B n m) (F : Domain (Free (n+m))) (E : Domain B) (f : (Free (n+m) → Prop) → Nat) : (presentation E).outside p (fun H => f (liftedBase p h H)) = (predicates F).sum (fun H => if allowed (E0 n m) H then F.card / sz F H * f H else 0) := by sorry
theorem external_weight (p : Projection z B) (h : OfType B n m) (F : Domain (Free (n+m))) (E : Domain B) (bc : b ≤ c) (mc : m ≤ c) (cr : c ≤ n+m) : (presentation E).outside p (fun H => if classAt F (E0 n m).val b c (liftedBase p h H) then 1 else 0) = gauss (n+m-m) (c-m) * gauss c b * 2^(b*(n+m-c)+2*(n+m)-b-c) := by sorry
def quotient (s : Point B) : Onto B (Space s) := ⟨s.property.coset,fun _ _ => rfl, fun q => Quotient.exists_rep q⟩
theorem doubles_image (q : Onto (Free r) B) (x : B) : rangeTwo x ↔ ∃ a, W a ∧ q.map a = x := by sorry
theorem double_size (q : Onto (Free r) B) (F : Domain (Free r)) (E : Domain B) : sz F W = sz F (soc q.kernel.val) * sz E rangeTwo := by sorry
theorem double_quotient (q : Onto (Free r) B) (F : Domain (Free r)) (E : Domain B) (s : Point B) : sz F (soc (q.pull s).val) * sz (spaces E s) rangeTwo = 2^r := by sorry
def defect (E : Domain B) (s t : Point B) := Nat.log2 (sz (spaces E (Types.join s t)) rangeTwo)
def codim (F : Domain (Free r)) (U V : Free r → Prop) := r - Nat.log2 (sz F (soc (SumMem U V)))
theorem double_power (q : Onto (Free r) B) (F : Domain (Free r)) (E : Domain B) (s t : Point B) : sz (spaces E (Types.join s t)) rangeTwo = 2^(codim F (q.pull s).val (q.pull t).val) := by sorry
theorem defect_codim (h : OfType B n m) (F : Domain (Free (n+m))) (E : Domain B) (s t : Point B) : defect E s t = codim F ((projection h).pull s).val ((projection h).pull t).val := by sorry
theorem actual_codim (p : Projection z B) (h : OfType B n m) (F : Domain (Free (n+m))) (E : Domain B) (s t : Point B) (a : Space s) (b : Space t) : defect E s t = codim F (liftedBase p h (p.extLabel s.property a)) (liftedBase p h (p.extLabel t.property b)) := by sorry
theorem quotient_soc (E : Domain B) (s : Point B) : sz (spaces E s) W = 1 + (model E).above s := by sorry
def good (p : Projection z B) (E : Domain B) (s t : Point B) := (spaces E s).sum (fun a => (spaces E t).sum (fun b => if Permutes z (p.extLabel s.property a) (p.extLabel t.property b) then 1 else 0))
theorem good_double (p : Projection z B) (E : Domain B) (s t : Point B) : good p E s t * sz (spaces E (Types.join s t)) rangeTwo = (spaces E s).card * (spaces E t).card := by sorry
theorem conditional (p : Projection z B) (h : OfType B n m) (E : Domain B) (s t : Point B) : good p E s t * 2^(defect E s t) = (spaces E s).card * (spaces E t).card := by sorry
def sample (F : Domain (Free (n+m))) (f : (Free (n+m) → Prop) → Nat) := (predicates F).sum fun H => if allowed (E0 n m) H then F.card / sz F H * f H else 0
def moment (F : Domain (Free (n+m))) (f : Nat → Nat) := sample F fun H => sample F fun K => f (codim F H K)
theorem sample_eq (p : Projection z B) (h : OfType B n m) (F : Domain (Free (n+m))) (E : Domain B) (f : (Free (n+m) → Prop) → Nat) : sample F f = (presentation E).outside p (fun H => f (liftedBase p h H)) := by sorry
theorem sample_total (p : Projection z B) (h : OfType B n m) (F : Domain (Free (n+m))) (E : Domain B) (w : Nat) : sample F (fun _ => w) = Presentation.E (model E)*w := by sorry
theorem pair_sample (p : Projection z B) (h : OfType B n m) (F : Domain (Free (n+m))) (E : Domain B) (f : (Free (n+m) → Prop) → (Free (n+m) → Prop) → Nat) : (sample F (fun U => sample F (f U))) = (presentation E).outside p (fun H => (presentation E).outside p (fun K => f (liftedBase p h H) (liftedBase p h K))) := by sorry
theorem pair_law (p : Projection z B) (h : OfType B n m) (F : Domain (Free (n+m))) (E : Domain B) (f : Nat → Nat) : moment F f = (presentation E).outside p (fun H => (presentation E).outside p (fun K => f (codim F (liftedBase p h H) (liftedBase p h K)))) := by sorry
theorem moment_const (p : Projection z B) (h : OfType B n m) (F : Domain (Free (n+m))) (E : Domain B) : moment F (fun _ => 1) = (Presentation.E (model E))^2 := by sorry
theorem reorder (p : Projection z B) (E : Domain B) (f : (A × Bool → Prop) → (A × Bool → Prop) → Nat) : (presentation E).outside p (fun H => (presentation E).outside p (f H)) = (points E).sum (fun s => (points E).sum (fun t => (spaces E s).sum (fun a => (spaces E t).sum (fun b => f (p.extLabel s.property a) (p.extLabel t.property b))))) := by sorry
theorem moment_quotient (p : Projection z B) (h : OfType B n m) (F : Domain (Free (n+m))) (E : Domain B) (f : Nat → Nat) : moment F f = (points E).sum fun s => (points E).sum fun t => (spaces E s).card * (spaces E t).card * f (defect E s t) := by sorry
theorem defect_bound (h : OfType B n m) (E : Domain B) (s t : Point B) : defect E s t ≤ n+m := by sorry
theorem expected_success (p : Projection z B) (h : OfType B n m) (F : Domain (Free (n+m))) (E : Domain B) : pairs z ((presentation E).outside p) * 2^(n+m) = moment F (fun x => 2^(n+m-x)) := by sorry
theorem outside_mean (p : Projection z B) (h : OfType B n m) (F : Domain (Free (n+m))) (E : Domain B) : pairProbability z ((presentation E).outside p) = (moment F (fun x => 2^(n+m-x)) : Rat) / (((moment F (fun _ => 1))*2^(n+m) : Nat) : Rat) := by sorry
end
end Dicyclic.Cover
end
