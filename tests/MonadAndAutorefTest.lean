import Transport.Autoref

open Transport.Parametricity

namespace MonadTest

abbrev Entry := Nat × Nat
abbrev Store := List Entry
abbrev Table := Array Entry

def Valid (t : Table) := ∀ e ∈ t.toList, 0 < e.1
def Matches : Rel Store Table := fun xs t => t.toList = xs.reverse ∧ Valid t

instance : DomainRightTotal Matches Valid where
  domainRightTotal t h := ⟨t.toList.reverse, by rw [Matches, List.reverse_reverse]; exact ⟨rfl, h⟩⟩

def insert (key value : Nat) (s : Store) : Store := (key + 1, value) :: s
def push (key value : Nat) (t : Table) : Table := t.push (key + 1, value)

@[parametric] theorem insert_push :
    Rel.arr Eq (Rel.arr Eq (Rel.arr Matches Matches)) insert push := by
  intro k l hk v w hv s t h
  subst l w
  obtain ⟨he, ht⟩ := h
  constructor
  · rw [push, Array.toList_push, he, insert, List.reverse_cons]
  · intro e hm
    rw [push, Array.toList_push, List.mem_append, List.mem_singleton] at hm
    cases hm with
    | inl h => exact ht e h
    | inr h => subst e; exact Nat.succ_pos _

def writeAll (xs : List Nat) : ExceptT Nat (StateM Store) Unit := do
  for x in xs do
    if x == 0 then throw 0
    modify (insert x (x + 1))

def writeVec (xs : Array Nat) : ExceptT Nat (StateM Table) Unit := do
  for x in xs do
    if x == 0 then throw 0
    modify (push x (x + 1))

theorem write_rel :
    Rel.arr (ListArrayRel Eq) (ExceptTRel Eq (StateTRel Matches IdRel) Eq) writeAll writeVec := by
  monad_rel [Matches]

theorem write_ok (s : Store) : ((writeAll [1, 2]).run.run s).1 = .ok () := rfl

theorem writeVec_ok : ∀ t, Valid t → ((writeVec #[1, 2]).run.run t).1 = .ok () := by
  refine transfer_forall_domain (R := Matches) (P := fun s => ((writeAll [1, 2]).run.run s).1 = .ok ())
    ?_ write_ok
  intro s t h ok
  have sim : ExceptRel Eq Eq ((writeAll [1, 2]).run.run s).1 ((writeVec #[1, 2]).run.run t).1 :=
    (write_rel [1, 2] #[1, 2] (listRel_refl _) s t h).1
  rw [ok] at sim
  cases sim with
  | ok r => exact congrArg Except.ok r.symm

structure Frame where
  low : Nat
  high : Nat

def frame : Rel Frame Frame := fun a b => a.low = b.low

def update : StateM Frame Nat := do
  let s ← get
  let n := s.high + 1
  modify fun t => { t with high := n }
  pure s.low

theorem noninterference : StateTRel frame IdRel Eq update update := by monad_rel

def refPass : StateM Nat Unit := do
  let s ← get
  set (s + s)

def fastPass : StateM Nat Unit := do
  let s ← get
  set (s * 2)

@[csimp] theorem replacePass : refPass = fastPass := by monad_rel

@[transport_unfold] def clean (xs : List Nat) := xs.map id
def increment (xs : List Nat) := (clean xs).map (· + 1)
#autoref incrementVec from increment via Rel.arr (ListArrayRel Eq) (ListArrayRel Eq)
example : incrementVec = Array.map (· + 1) := rfl
#guard incrementVec #[1, 4] == #[2, 5]

def steps (xs : List Nat) : StateM (List Nat) Unit := do
  let one ← pure 1
  for x in xs do
    modify fun l => (x + one) :: l
#autoref vecSteps from steps via ListArrayRel (@Eq Nat)
#guard ((vecSteps #[1, 2]).run #[9]).2 == #[3, 2, 9]

#autoref writeSynth from writeAll via
  Rel.arr (ListArrayRel Eq) (ExceptTRel Eq (StateTRel Matches IdRel) Eq)
#guard ((writeSynth #[1, 2]).run.run #[]).2 == #[(2, 2), (3, 3)]
#guard ((writeSynth #[1, 0, 2]).run.run #[]).2 == #[(2, 2)]

def slowOp (n : Nat) := n + n
def goodOp (n : Nat) := n * 2
def otherOp (n : Nat) := 2 * n

@[autoref_rule 50] theorem slow_other : Rel.arr Eq Eq slowOp otherOp := by
  intro x y h; subst y; exact (Nat.two_mul x).symm

@[autoref_rule 100] theorem slow_good (n : Nat) (_ : n ≥ 0) : slowOp n = goodOp n :=
  (Nat.mul_two n).symm

def algo (n : Nat) := slowOp n
#autoref efficient from algo
example : efficient = goodOp := rfl

#print axioms list_array_forIn_rel
#print axioms range_forIn_rel
#print axioms write_rel
#print axioms writeVec_ok
#print axioms noninterference
#print axioms replacePass
#print axioms increment_incrementVec_rel
#print axioms steps_vecSteps_rel
#print axioms writeAll_writeSynth_rel
#print axioms algo_efficient_rel
end MonadTest
