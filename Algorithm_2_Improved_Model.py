from dataclasses import dataclass
import time
import statistics

# Formula Classes
@dataclass(frozen=True)
class Pred:
    name: str
    args: tuple
    def __str__(self):
        return f"{self.name}({', '.join(self.args)})"

@dataclass(frozen=True)
class Top:
    def __str__(self):
        return "top"

@dataclass(frozen=True)
class Bottom:
    def __str__(self):
        return "bottom"

@dataclass(frozen=True)
class Not:
    formula: object
    def __str__(self):
        return f"not {self.formula}"

@dataclass(frozen=True)
class And:
    left: object
    right: object
    def __str__(self):
        return f"({self.left} and {self.right})"

@dataclass(frozen=True)
class Or:
    left: object
    right: object
    def __str__(self):
        return f"({self.left} or {self.right})"

@dataclass(frozen=True)
class Imp:
    left: object
    right: object
    def __str__(self):
        return f"({self.left} -> {self.right})"

@dataclass(frozen=True)
class Forall:
    var: str
    formula: object
    def __str__(self):
        return f"forall {self.var}. {self.formula}"

@dataclass(frozen=True)
class Exists:
    var: str
    formula: object
    def __str__(self):
        return f"exists {self.var}. {self.formula}"

@dataclass(frozen=True)
class Sequent:
    left: tuple
    right: tuple
    def __str__(self):
        left_side = ", ".join(str(f) for f in self.left)
        right_side = ", ".join(str(f) for f in self.right)
        return f"{left_side} ⊢ {right_side}"

# File Reader
def read_formulas(filename):
    formulas = []
    with open(filename, "r") as file:
        for line in file:
            line = line.strip()
            if line == "":
                continue
            formulas.append(line)
    return formulas

# Tokeniser
def tokenize(text):
    tokens = []
    i = 0
    while i < len(text):
        char = text[i]
        if char.isspace():
            i += 1
        elif text.startswith("->", i):
            tokens.append("->")
            i += 2
        elif char in ["(", ")", ",", "."]:
            tokens.append(char)
            i += 1
        elif char.isalnum() or char == "_":
            word = ""
            while i < len(text) and (text[i].isalnum() or text[i] == "_"):
                word += text[i]
                i += 1
            tokens.append(word)
        else:
            raise ValueError(f"Unknown character: {char}")
    return tokens

# Parser
class Parser:
    def __init__(self, tokens):
        self.tokens = tokens
        self.pos = 0

    def current(self):
        if self.pos < len(self.tokens):
            return self.tokens[self.pos]
        return None

    def eat(self, expected):
        if self.current() == expected:
            self.pos += 1
        else:
            raise ValueError(f"Expected {expected}, got {self.current()}")

    def parse_formula(self):
        return self.parse_imp()

    def parse_imp(self):
        left = self.parse_or()

        if self.current() == "->":
            self.eat("->")
            right = self.parse_imp()
            return Imp(left, right)
        return left

    def parse_or(self):
        left = self.parse_and()
        while self.current() == "or":
            self.eat("or")
            right = self.parse_and()
            left = Or(left, right)
        return left

    def parse_and(self):
        left = self.parse_not()

        while self.current() == "and":
            self.eat("and")
            right = self.parse_not()
            left = And(left, right)

        return left

    def parse_not(self):
        if self.current() == "not":
            self.eat("not")
            return Not(self.parse_not())

        return self.parse_quantifier()

    def parse_quantifier(self):
        if self.current() == "forall":
            self.eat("forall")
            var = self.current()
            self.pos += 1
            self.eat(".")
            formula = self.parse_formula()
            return Forall(var, formula)

        if self.current() == "exists":
            self.eat("exists")
            var = self.current()
            self.pos += 1
            self.eat(".")
            formula = self.parse_formula()
            return Exists(var, formula)

        return self.parse_atom()

    def parse_atom(self):
        if self.current() == "(":
            self.eat("(")
            formula = self.parse_formula()
            self.eat(")")
            return formula

        if self.current() == "top":
            self.eat("top")
            return Top()

        if self.current() == "bottom":
            self.eat("bottom")
            return Bottom()

        name = self.current()
        self.pos += 1
        self.eat("(")
        args = []
        while self.current() != ")":
            args.append(self.current())
            self.pos += 1
            if self.current() == ",":
                self.eat(",")
        self.eat(")")
        return Pred(name, tuple(args))

def parse(text):
    tokens = tokenize(text)
    parser = Parser(tokens)
    formula = parser.parse_formula()
    if parser.current() is not None:
        raise ValueError(f"Unexpected token: {parser.current()}")
    return formula

# Substitution
def substitute(formula, old_var, new_term):
    if isinstance(formula, Pred):
        new_args = []
        for arg in formula.args:
            if arg == old_var:
                new_args.append(new_term)
            else:
                new_args.append(arg)
        return Pred(formula.name, tuple(new_args))

    if isinstance(formula, Not):
        return Not(substitute(formula.formula, old_var, new_term))

    if isinstance(formula, And):
        return And(
            substitute(formula.left, old_var, new_term),
            substitute(formula.right, old_var, new_term)
        )

    if isinstance(formula, Or):
        return Or(
            substitute(formula.left, old_var, new_term),
            substitute(formula.right, old_var, new_term)
        )

    if isinstance(formula, Imp):
        return Imp(
            substitute(formula.left, old_var, new_term),
            substitute(formula.right, old_var, new_term)
        )

    if isinstance(formula, Forall):
        if formula.var == old_var:
            return formula

        return Forall(
            formula.var,
            substitute(formula.formula, old_var, new_term)
        )

    if isinstance(formula, Exists):
        if formula.var == old_var:
            return formula

        return Exists(
            formula.var,
            substitute(formula.formula, old_var, new_term)
        )
    return formula

# Fresh Terms
fresh_counter = 0

def fresh_term():
    global fresh_counter
    fresh_counter += 1
    return f"c{fresh_counter}"

# Formula Key
def formula_key(formula):
    return str(formula)

# Proof Search Statistics
stats = {
    "nodes_visited": 0,
    "branches_created": 0,
    "branch_checks": 0,
    "short_circuits": 0,
    "max_depth": 0
}

# Term Collection
def collect_terms_from_formula(formula, bound_vars=None):
    if bound_vars is None:
        bound_vars = []
    terms = []

    if isinstance(formula, Pred):
        for arg in formula.args:
            if arg not in bound_vars:
                terms.append(arg)

    elif isinstance(formula, Not):
        terms += collect_terms_from_formula(formula.formula, bound_vars)

    elif isinstance(formula, And):
        terms += collect_terms_from_formula(formula.left, bound_vars)
        terms += collect_terms_from_formula(formula.right, bound_vars)

    elif isinstance(formula, Or):
        terms += collect_terms_from_formula(formula.left, bound_vars)
        terms += collect_terms_from_formula(formula.right, bound_vars)

    elif isinstance(formula, Imp):
        terms += collect_terms_from_formula(formula.left, bound_vars)
        terms += collect_terms_from_formula(formula.right, bound_vars)

    elif isinstance(formula, Forall):
        new_bound_vars = bound_vars.copy()
        new_bound_vars.append(formula.var)
        terms += collect_terms_from_formula(formula.formula, new_bound_vars)

    elif isinstance(formula, Exists):
        new_bound_vars = bound_vars.copy()
        new_bound_vars.append(formula.var)
        terms += collect_terms_from_formula(formula.formula, new_bound_vars)
    return terms

def collect_terms_from_sequent(sequent):
    terms = []
    for formula in sequent.left:
        terms += collect_terms_from_formula(formula)

    for formula in sequent.right:
        terms += collect_terms_from_formula(formula)

    unique_terms = []
    for term in terms:
        if term not in unique_terms:
            unique_terms.append(term)
    return unique_terms

# Sequents
def make_initial_sequent(formula):
    return Sequent(tuple(), (formula,))

# Closing Rule
def is_closed(sequent):
    for formula in sequent.right:
        if isinstance(formula, Top):
            return True

    for formula in sequent.left:
        if isinstance(formula, Bottom):
            return True

    for left_formula in sequent.left:
        for right_formula in sequent.right:
            if left_formula == right_formula:
                return True
    return False

# Remove Duplicate Formulas
def remove_duplicates(items):
    result = []
    for item in items:
        if item not in result:
            result.append(item)
    return tuple(result)

def normalise_sequent(sequent):
    return Sequent(
        remove_duplicates(sequent.left),
        remove_duplicates(sequent.right)
    )

# Rules
def apply_and_left(sequent):
    new_sequents = []
    for formula in sequent.left:
        if isinstance(formula, And):
            new_left = list(sequent.left)
            new_right = list(sequent.right)
            new_left.remove(formula)
            new_left.append(formula.left)
            new_left.append(formula.right)
            new_sequents.append(Sequent(tuple(new_left), tuple(new_right)))
    return new_sequents

def apply_or_right(sequent):
    new_sequents = []
    for formula in sequent.right:
        if isinstance(formula, Or):
            new_left = list(sequent.left)
            new_right = list(sequent.right)
            new_right.remove(formula)
            new_right.append(formula.left)
            new_right.append(formula.right)
            new_sequents.append(Sequent(tuple(new_left), tuple(new_right)))
    return new_sequents

def apply_imp_right(sequent):
    new_sequents = []
    for formula in sequent.right:
        if isinstance(formula, Imp):
            new_left = list(sequent.left)
            new_right = list(sequent.right)
            new_right.remove(formula)
            new_left.append(formula.left)
            new_right.append(formula.right)
            new_sequents.append(Sequent(tuple(new_left), tuple(new_right)))
    return new_sequents

def apply_not_left(sequent):
    new_sequents = []
    for formula in sequent.left:
        if isinstance(formula, Not):
            new_left = list(sequent.left)
            new_right = list(sequent.right)
            new_left.remove(formula)
            new_right.append(formula.formula)
            new_sequents.append(Sequent(tuple(new_left), tuple(new_right)))
    return new_sequents

def apply_not_right(sequent):
    new_sequents = []
    for formula in sequent.right:
        if isinstance(formula, Not):
            new_left = list(sequent.left)
            new_right = list(sequent.right)
            new_right.remove(formula)
            new_left.append(formula.formula)
            new_sequents.append(Sequent(tuple(new_left), tuple(new_right)))
    return new_sequents

def apply_forall_right(sequent):
    new_sequents = []
    for formula in sequent.right:
        if isinstance(formula, Forall):
            new_left = list(sequent.left)
            new_right = list(sequent.right)
            new_right.remove(formula)
            c = fresh_term()
            instantiated = substitute(formula.formula, formula.var, c)
            new_right.append(instantiated)
            new_sequents.append(Sequent(tuple(new_left), tuple(new_right)))
    return new_sequents

def apply_exists_left(sequent):
    new_sequents = []
    for formula in sequent.left:
        if isinstance(formula, Exists):
            new_left = list(sequent.left)
            new_right = list(sequent.right)
            new_left.remove(formula)
            c = fresh_term()
            instantiated = substitute(formula.formula, formula.var, c)
            new_left.append(instantiated)
            new_sequents.append(Sequent(tuple(new_left), tuple(new_right)))
    return new_sequents

def apply_and_right(sequent):
    branches = []
    for formula in sequent.right:
        if isinstance(formula, And):
            right_without_formula = list(sequent.right)
            right_without_formula.remove(formula)

            left_branch = Sequent(
                tuple(sequent.left),
                tuple(right_without_formula + [formula.left])
            )
            right_branch = Sequent(
                tuple(sequent.left),
                tuple(right_without_formula + [formula.right])
            )
            branches.append([left_branch, right_branch])
    return branches

def apply_or_left(sequent):
    branches = []

    for formula in sequent.left:
        if isinstance(formula, Or):
            left_without_formula = list(sequent.left)
            left_without_formula.remove(formula)

            left_branch = Sequent(
                tuple(left_without_formula + [formula.left]),
                tuple(sequent.right)
            )
            right_branch = Sequent(
                tuple(left_without_formula + [formula.right]),
                tuple(sequent.right)
            )
            branches.append([left_branch, right_branch])
    return branches

def apply_imp_left(sequent):
    branches = []
    for formula in sequent.left:
        if isinstance(formula, Imp):
            left_without_formula = list(sequent.left)
            left_without_formula.remove(formula)

            left_branch = Sequent(
                tuple(left_without_formula),
                tuple(list(sequent.right) + [formula.left])
            )
            right_branch = Sequent(
                tuple(left_without_formula + [formula.right]),
                tuple(sequent.right)
            )
            branches.append([left_branch, right_branch])
    return branches

def apply_forall_left(sequent, used_terms):
    new_sequents = []
    terms = collect_terms_from_sequent(sequent)
    for formula in sequent.left:
        if isinstance(formula, Forall):
            key = formula_key(formula)
            if key not in used_terms:
                used_terms[key] = []
            for term in terms:
                if term not in used_terms[key]:
                    new_left = list(sequent.left)
                    new_right = list(sequent.right)
                    new_left.remove(formula)
                    instantiated = substitute(formula.formula, formula.var, term)
                    new_left.append(instantiated)
                    new_used_terms = used_terms.copy()
                    new_used_terms[key] = used_terms[key].copy()
                    new_used_terms[key].append(term)
                    new_sequents.append(
                        (Sequent(tuple(new_left), tuple(new_right)), new_used_terms)
                    )
                    return new_sequents
    return new_sequents

def apply_exists_right(sequent, used_terms):
    new_sequents = []
    terms = collect_terms_from_sequent(sequent)
    for formula in sequent.right:
        if isinstance(formula, Exists):
            key = formula_key(formula)
            if key not in used_terms:
                used_terms[key] = []
            for term in terms:
                if term not in used_terms[key]:
                    new_left = list(sequent.left)
                    new_right = list(sequent.right)
                    new_right.remove(formula)
                    instantiated = substitute(formula.formula, formula.var, term)
                    new_right.append(instantiated)
                    new_used_terms = used_terms.copy()
                    new_used_terms[key] = used_terms[key].copy()
                    new_used_terms[key].append(term)
                    new_sequents.append(
                        (Sequent(tuple(new_left), tuple(new_right)), new_used_terms)
                    )
                    return new_sequents
    return new_sequents

def apply_forall_left_fresh(sequent, used_terms):
    new_sequents = []
    for formula in sequent.left:
        if isinstance(formula, Forall):
            key = formula_key(formula)
            if key not in used_terms:
                used_terms[key] = []
            c = fresh_term()
            new_left = list(sequent.left)
            new_right = list(sequent.right)
            new_left.remove(formula)
            instantiated = substitute(formula.formula, formula.var, c)
            new_left.append(instantiated)
            new_used_terms = used_terms.copy()
            new_used_terms[key] = used_terms[key].copy()
            new_used_terms[key].append(c)
            new_sequents.append(
                (Sequent(tuple(new_left), tuple(new_right)), new_used_terms)
            )
            return new_sequents
    return new_sequents

def apply_exists_right_fresh(sequent, used_terms):
    new_sequents = []

    for formula in sequent.right:
        if isinstance(formula, Exists):
            key = formula_key(formula)
            if key not in used_terms:
                used_terms[key] = []
            c = fresh_term()
            new_left = list(sequent.left)
            new_right = list(sequent.right)
            new_right.remove(formula)
            instantiated = substitute(formula.formula, formula.var, c)
            new_right.append(instantiated)
            new_used_terms = used_terms.copy()
            new_used_terms[key] = used_terms[key].copy()
            new_used_terms[key].append(c)
            new_sequents.append(
                (Sequent(tuple(new_left), tuple(new_right)), new_used_terms)
            )
            return new_sequents
    return new_sequents

# Proof Search
def prove(sequent, used_terms=None, depth=0):
    if used_terms is None:
        used_terms = {}

    sequent = normalise_sequent(sequent)

    stats["nodes_visited"] += 1
    if depth > stats["max_depth"]:
        stats["max_depth"] = depth

    # Closing rules
    if is_closed(sequent):
        return True

    # Non-branching rules

    # AndL
    for new_seq in apply_and_left(sequent):
        return prove(new_seq, used_terms.copy(), depth + 1)

    # OrR
    for new_seq in apply_or_right(sequent):
        return prove(new_seq, used_terms.copy(), depth + 1)

    # ImpR
    for new_seq in apply_imp_right(sequent):
        return prove(new_seq, used_terms.copy(), depth + 1)

    # NotL
    for new_seq in apply_not_left(sequent):
        return prove(new_seq, used_terms.copy(), depth + 1)

    # NotR
    for new_seq in apply_not_right(sequent):
        return prove(new_seq, used_terms.copy(), depth + 1)

    # ForallR
    for new_seq in apply_forall_right(sequent):
        return prove(new_seq, used_terms.copy(), depth + 1)

    # ExistsL
    for new_seq in apply_exists_left(sequent):
        return prove(new_seq, used_terms.copy(), depth + 1)

    # Branching rules

    # AndR branching
    for branch in apply_and_right(sequent):
        stats["branches_created"] += 1

        for seq in branch:
            stats["branch_checks"] += 1

            if not prove(seq, used_terms.copy(), depth + 1):
                stats["short_circuits"] += 1
                return False

        return True

    # OrL branching
    for branch in apply_or_left(sequent):
        stats["branches_created"] += 1

        for seq in branch:
            stats["branch_checks"] += 1

            if not prove(seq, used_terms.copy(), depth + 1):
                stats["short_circuits"] += 1
                return False

        return True

    # ImpL branching
    for branch in apply_imp_left(sequent):
        stats["branches_created"] += 1

        for seq in branch:
            stats["branch_checks"] += 1

            if not prove(seq, used_terms.copy(), depth + 1):
                stats["short_circuits"] += 1
                return False

        return True

    # ForallL with existing unused term
    for new_seq, new_used_terms in apply_forall_left(sequent, used_terms.copy()):
        return prove(new_seq, new_used_terms, depth + 1)

    # ExistsR with existing unused term
    for new_seq, new_used_terms in apply_exists_right(sequent, used_terms.copy()):
        return prove(new_seq, new_used_terms, depth + 1)

    # ForallL with fresh term
    for new_seq, new_used_terms in apply_forall_left_fresh(sequent, used_terms.copy()):
        return prove(new_seq, new_used_terms, depth + 1)

    # ExistsR with fresh term
    for new_seq, new_used_terms in apply_exists_right_fresh(sequent, used_terms.copy()):
        return prove(new_seq, new_used_terms, depth + 1)

    # No rule applies
    return False

# Run One Formula
def run_formula(text):
    global fresh_counter
    fresh_counter = 0
    formula = parse(text)
    sequent = make_initial_sequent(formula)
    start_time = time.perf_counter()
    result = prove(sequent)
    end_time = time.perf_counter()
    elapsed_time = end_time - start_time

    print(text, "=>", result, "| Time:", f"{elapsed_time:.6f}", "seconds")
    return result, elapsed_time

# Main Program
if __name__ == "__main__":

    print("\nReading formulas from formulas.txt")

    try:
        lines = read_formulas("formulas.txt")
        print("Line count:", len(lines))
        results = []
        times = []
        stats = {
            "nodes_visited": 0,
            "branches_created": 0,
            "branch_checks": 0,
            "short_circuits": 0,
            "max_depth": 0
        }
        total_start = time.perf_counter()
        for line in lines:
            result, elapsed_time = run_formula(line)
            results.append(result)
            times.append(elapsed_time)
        total_end = time.perf_counter()
        total_time = total_end - total_start
        solved_count = results.count(True)
        failed_count = results.count(False)
        mean_time = statistics.mean(times)
        if len(times) > 1:
            std_time = statistics.stdev(times)
        else:
            std_time = 0

        print("\nBenchmark Summary")
        print("Total formulas:", len(lines))
        print("Solved:", solved_count)
        print("Failed:", failed_count)
        print("Total time:", f"{total_time:.6f}", "seconds")
        print("Mean time:", f"{mean_time:.6f}", "seconds")
        print("Standard deviation:", f"{std_time:.6f}", "seconds")
        print("Nodes visited:", stats["nodes_visited"])
        print("Branches created:", stats["branches_created"])
        print("Branch checks:", stats["branch_checks"])
        print("Short circuits:", stats["short_circuits"])
        print("Max depth:", stats["max_depth"])

    except FileNotFoundError:
        print("No formulas.txt file found.")