#include <bits/stdc++.h>
#include <thread>

using namespace std;

const double eps = 1e-9;
const int INF = 1e9;

const int MAXN = 100;
const int MAXWSTSIZE = 3;

// ===== Tabu Search parameters =====
const int TABU_TENURE_MIN = 7;
const int TABU_TENURE_MAX = 15;
const int TS_MAX_ITER     = 5000;
const int TS_NO_IMPROVE   = 400;

const int TS_REPEAT = 1;

// ===== Structures =====

struct CandidateMove {
    int srcWst;
    int srcTaskIdx;
    int dstWst;
    int dstTaskIdx; // -1 = relocate, >= 0 = swap
};

struct TabuEntry {
    bool isSwap;
    int task1;
    int task2;
    int fromWst;
    int toWst;
    int expireIter;
};

struct task {
    string machine;
    string machine_name;
    int type;
    double worktime;
    int status;
    int level;
    vector<int> edge, originEdge;
    vector<int> revEdge;
};

struct edge_reserve {
    vector<int> edge, originEdge;
    vector<int> revEdge;
};

struct workstationStat {
    int workers;
    int workerSaved;
    int tasks;
    double totalWorktime;
    double Rj;
};

// SI variant: solution uses SI and R (no minusEpsilon, no avgRj)
struct solution {
    int workers;
    vector<vector<int>> workstations;
    double R;
    double SI;
};

int N, NConst;
double Delta;
task taskList[MAXN + 5];
edge_reserve edge_rs[MAXN + 5];

solution curRes, finalRes;
set<int> reachableTask;
set<int> workstationElements;

// ===== Comparison (SI primary, R²×W secondary) =====

bool cmpSolution(const solution& X, const solution& Y) {
    if (X.workers > NConst) return false;
    if (Y.workers > NConst) return true;
    if (fabs(X.SI - Y.SI) > eps) return X.SI < Y.SI;
    if (fabs(X.R * X.R * (double)X.workstations.size()
             - Y.R * Y.R * (double)Y.workstations.size()) > eps)
        return X.R * X.R * (double)X.workstations.size()
             < Y.R * Y.R * (double)Y.workstations.size();
    return false;
}

// ===== Input =====

void readInput() {
    cin >> N >> NConst >> Delta;
    Delta /= 100.0;
    for (int i = 1; i <= N; i++) {
        int ign;
        cin >> ign >> taskList[i].machine >> taskList[i].type
            >> taskList[i].worktime >> taskList[i].level;
        taskList[i].status = 1;
    }
    int M; cin >> M;
    while (M--) {
        int u, v; cin >> u >> v;
        taskList[u].edge.push_back(v); taskList[u].originEdge.push_back(v);
        taskList[v].revEdge.push_back(u);
        edge_rs[u].edge.push_back(v); edge_rs[u].originEdge.push_back(v);
        edge_rs[v].revEdge.push_back(u);
    }
}

// ===== Validity checks (unchanged from SA_SI) =====

bool dfs1(int u, int rev) {
    if (rev == -1
        && workstationElements.find(u) == workstationElements.end()
        && reachableTask.find(u) != reachableTask.end())
        return true;
    reachableTask.insert(u * rev);
    if (rev == 1) {
        for (int v : taskList[u].edge) {
            if (taskList[v].status < 0) v = -taskList[v].status;
            if (reachableTask.find(v * rev) == reachableTask.end()) dfs1(v, rev);
        }
    } else {
        for (int v : taskList[u].revEdge) {
            if (taskList[v].status < 0) v = -taskList[v].status;
            if (reachableTask.find(v * rev) == reachableTask.end() && dfs1(v, rev))
                return true;
        }
    }
    return false;
}

bool tooLargeOrBadPair(const vector<int>& wst) {
    if ((int)wst.size() > MAXWSTSIZE) return true;
    set<string> machine;
    for (int x : wst) machine.insert(taskList[x].machine);
    if ((int)machine.size() > 2) return true;
    set<int> type;
    for (int x : wst) type.insert(taskList[x].type);
    if ((int)machine.size() == 2) {
        if ((int)type.size() == 1 && type.find(1) != type.end()) return true;
        if (type.find(1) != type.end() && type.find(2) != type.end()) return true;
    }
    return false;
}

bool validWorkstation(vector<int> wst) {
    if (tooLargeOrBadPair(wst)) return false;
    reachableTask.clear(); workstationElements.clear();
    for (int x : wst) { workstationElements.insert(x); dfs1(x, 1); }
    for (int x : wst) if (dfs1(x, -1)) return false;
    return true;
}

thread_local int visits[MAXN + 5];
thread_local int visitsCnt = 0;

int findWorkstationIndex(int u, const solution* sol) {
    for (int i = 0; i < (int)sol->workstations.size(); i++)
        for (int x : sol->workstations[i])
            if (x == u) return i;
    return -1;
}

bool dfs2(int u, int curWorkstationIndex, const solution* sol) {
    visits[u] = visitsCnt;
    int uWsi = findWorkstationIndex(u, sol);
    for (int v : sol->workstations[uWsi]) {
        if (visits[v] != visitsCnt && dfs2(v, curWorkstationIndex, sol)) return true;
    }
    for (int v : taskList[u].originEdge) {
        int vWsi = findWorkstationIndex(v, sol);
        if (uWsi != curWorkstationIndex && vWsi == curWorkstationIndex) return true;
        if (visits[v] == visitsCnt) continue;
        if (dfs2(v, curWorkstationIndex, sol)) return true;
    }
    return false;
}

bool validSolution(const solution* sol) {
    for (int i = 0; i < (int)sol->workstations.size(); i++)
        if (tooLargeOrBadPair(sol->workstations[i])) return false;
    for (int i = 0; i < (int)sol->workstations.size(); i++) {
        visitsCnt++;
        if (dfs2(sol->workstations[i][0], i, sol)) return false;
    }
    return true;
}

// ===== Workstation stat (SI version — no minusEpsilon) =====

workstationStat calWorkstationStat(const vector<int>& wst, double R) {
    workstationStat stat; stat.totalWorktime = 0;
    int baseWorkers = 0;
    for (int x : wst) {
        stat.totalWorktime += taskList[x].worktime;
        double t = taskList[x].worktime;
        if      (t <= R)   baseWorkers += 1;
        else if (t <= 2*R) baseWorkers += 2;
        else               baseWorkers += 3;
    }
    if      (stat.totalWorktime <= R*(1.0+Delta)+eps)   { stat.workers = 1; }
    else if (stat.totalWorktime <= 2*R*(1.0+Delta)+eps) { stat.workers = 2; }
    else                                                 { stat.workers = 3; }
    stat.workerSaved = baseWorkers - stat.workers;
    stat.Rj   = stat.totalWorktime / stat.workers;
    stat.tasks = (int)wst.size();
    return stat;
}

// ===== calSolutionStat for SI (Algorithm 2) =====

typedef pair<int, int> ii;
typedef pair<double, ii> pdii;

bool cmpPdii(const pdii& X, const pdii& Y) {
    if (fabs(X.first - Y.first) > eps) return X.first < Y.first;
    return false;
}

void calSolutionStat(solution* sol) {
    vector<workstationStat> wstStats;
    vector<pdii> potentialR;
    sol->SI      = INF;
    sol->workers = INF;
    sol->R       = INF;

    double sumRj = 0, sumSquaredRj = 0;
    int curWorkers = (int)sol->workstations.size();

    for (int i = 0; i < (int)sol->workstations.size(); i++) {
        wstStats.push_back(calWorkstationStat(sol->workstations[i], INF));
        sumRj        += wstStats.back().Rj;
        sumSquaredRj += wstStats.back().Rj * wstStats.back().Rj;
        for (int j = 1; j <= 3; j++) {
            potentialR.push_back(pdii(
                wstStats.back().totalWorktime / ((double)j * (1.0 + Delta)),
                ii(j, i)));
        }
    }
    sort(potentialR.begin(), potentialR.end(), cmpPdii);

    double lastR = INF;
    while (!potentialR.empty()) {
        pdii tmp   = potentialR.back();
        double tmpR = tmp.first;
        double tmpM = (double)sol->workstations.size();

        if (sumRj / tmpM + eps < lastR) {
            double bestR = (sumRj / tmpM + eps >= tmpR) ? sumRj / tmpM : tmpR;
            double candSI = tmpM * bestR * bestR - 2.0 * bestR * sumRj + sumSquaredRj;
            if (curWorkers <= NConst
                && (candSI + eps < sol->SI
                    || (fabs(candSI - sol->SI) < eps && bestR + eps < sol->R))) {
                sol->SI      = candSI;
                sol->R       = bestR;
                sol->workers = curWorkers;
            }
        }

        lastR = tmpR;
        while (!potentialR.empty() && fabs(potentialR.back().first - lastR) < eps) {
            tmp = potentialR.back();
            if (tmp.second.first == 3) return;
            if (++curWorkers > NConst) return;
            sumRj        -= wstStats[tmp.second.second].Rj;
            sumSquaredRj -= wstStats[tmp.second.second].Rj * wstStats[tmp.second.second].Rj;
            wstStats[tmp.second.second].workers++;
            wstStats[tmp.second.second].Rj =
                wstStats[tmp.second.second].totalWorktime
                / (double)wstStats[tmp.second.second].workers;
            sumRj        += wstStats[tmp.second.second].Rj;
            sumSquaredRj += wstStats[tmp.second.second].Rj * wstStats[tmp.second.second].Rj;
            potentialR.pop_back();
        }
    }
}

// ===== Initial solution =====

vector<int> curBestWorkstation;

void cmpWorkstation(vector<int> wst) {
    if (rand() % 100 >= 50) curBestWorkstation = wst;
}

void findWorkstation(int t, vector<int> wst, int lastTask) {
    if (lastTask != 0) { taskList[lastTask].status = 2; wst.push_back(lastTask); }
    if (t == MAXWSTSIZE) {
        if (validWorkstation(wst)) cmpWorkstation(wst);
    } else {
        findWorkstation(t + 1, wst, 0);
        for (int i = 1; i <= N; i++)
            if (taskList[i].status == 1) findWorkstation(t + 1, wst, i);
    }
    if (lastTask != 0) { taskList[lastTask].status = 1; wst.pop_back(); }
}

void resetAllVariable() {
    finalRes.workstations.clear(); finalRes.workers = INF;
    finalRes.SI = INF; finalRes.R = INF;
    curRes.workstations.clear(); curRes.workers = INF;
    curRes.SI = INF; curRes.R = INF;
    for (int i = 1; i <= N; i++) {
        taskList[i].status = 1;
        taskList[i].edge.clear(); taskList[i].originEdge.clear(); taskList[i].revEdge.clear();
        for (int x : edge_rs[i].edge)       taskList[i].edge.push_back(x);
        for (int x : edge_rs[i].originEdge) taskList[i].originEdge.push_back(x);
        for (int x : edge_rs[i].revEdge)    taskList[i].revEdge.push_back(x);
    }
}

void findSolution() {
    resetAllVariable();
    while (true) {
        bool remain = false;
        int zeroInDegreeNode = -1;
        for (int u = 1; u <= N; u++) {
            if (taskList[u].status != 1) continue;
            bool zeroInDegree = true;
            for (int x : taskList[u].revEdge)
                if (taskList[x].status > 0) { zeroInDegree = false; break; }
            if (zeroInDegree) { zeroInDegreeNode = u; remain = true; break; }
        }
        if (!remain) break;
        int curNode = zeroInDegreeNode;
        curBestWorkstation.clear(); curBestWorkstation.push_back(curNode);
        vector<int> workstation;
        findWorkstation(1, workstation, curNode);
        taskList[curNode].status = 0;
        for (int j = 1; j < (int)curBestWorkstation.size(); j++) {
            int x = curBestWorkstation[j];
            for (int k : taskList[x].edge)    taskList[curNode].edge.push_back(k);
            taskList[x].edge.clear();
            for (int k : taskList[x].revEdge) taskList[curNode].revEdge.push_back(k);
            taskList[x].revEdge.clear();
            taskList[x].status = -curNode;
        }
        curRes.workstations.push_back(curBestWorkstation);
    }
    calSolutionStat(&curRes);
    finalRes = curRes;
}

// ===== Print solution =====

void printSolution(solution sol) {
    if (sol.workers > NConst) { cout << "No solution" << endl; return; }
    calSolutionStat(&sol);
    int totalWorkers = 0, totalWorkerSaved = 0;
    cout.precision(3);
    cout << "Optimal SI = " << fixed << sol.SI << " (R = " << sol.R << ")" << endl;
    for (auto& w : sol.workstations) sort(w.begin(), w.end());
    sort(sol.workstations.begin(), sol.workstations.end());
    cout << (int)sol.workstations.size() << " workstations" << endl;
    for (int i = 0; i < (int)sol.workstations.size(); i++) {
        cout << "Workstation " << i+1 << ":";
        for (int x : sol.workstations[i]) cout << " " << x;
        workstationStat stat = calWorkstationStat(sol.workstations[i], sol.R);
        totalWorkers     += stat.workers;
        totalWorkerSaved += stat.workerSaved;
        cout << " -- W: " << stat.workers << ", S: " << stat.workerSaved
             << ", T: " << stat.totalWorktime << ", Rj: " << stat.Rj
             << " (idle: " << sol.R - stat.Rj << ")" << endl;
    }
    cout << totalWorkers << " workers, " << totalWorkerSaved << " saved" << endl;
}

// ===== Tabu Search core =====

bool isTabu(const CandidateMove& cand, const solution& from,
            const vector<TabuEntry>& tabuList, int iter)
{
    if (cand.dstTaskIdx == -1) {
        int taskMoved = from.workstations[cand.srcWst][cand.srcTaskIdx];
        for (const auto& e : tabuList) {
            if (e.expireIter <= iter) continue;
            if (!e.isSwap && e.task1 == taskMoved
                && e.fromWst == cand.dstWst && e.toWst == cand.srcWst)
                return true;
        }
    } else {
        int t1 = from.workstations[cand.srcWst][cand.srcTaskIdx];
        int t2 = from.workstations[cand.dstWst][cand.dstTaskIdx];
        for (const auto& e : tabuList) {
            if (e.expireIter <= iter) continue;
            if (e.isSwap && ((e.task1 == t1 && e.task2 == t2)
                             || (e.task1 == t2 && e.task2 == t1)))
                return true;
        }
    }
    return false;
}

void addTabu(const CandidateMove& cand, const solution& from,
             vector<TabuEntry>& tabuList, int iter)
{
    TabuEntry e;
    int tenure = TABU_TENURE_MIN + rand() % (TABU_TENURE_MAX - TABU_TENURE_MIN + 1);
    e.expireIter = iter + tenure;
    if (cand.dstTaskIdx == -1) {
        e.isSwap  = false;
        e.task1   = from.workstations[cand.srcWst][cand.srcTaskIdx];
        e.fromWst = cand.dstWst;
        e.toWst   = cand.srcWst;
        e.task2   = -1;
    } else {
        e.isSwap = true;
        e.task1  = from.workstations[cand.srcWst][cand.srcTaskIdx];
        e.task2  = from.workstations[cand.dstWst][cand.dstTaskIdx];
        e.fromWst = e.toWst = -1;
    }
    tabuList.push_back(e);
    tabuList.erase(
        remove_if(tabuList.begin(), tabuList.end(),
                  [&](const TabuEntry& x){ return x.expireIter <= iter; }),
        tabuList.end());
}

solution applyMove(const solution& from, const CandidateMove& cand) {
    solution to = from;
    int i = cand.srcWst, j = cand.srcTaskIdx, k = cand.dstWst;
    if (cand.dstTaskIdx == -1) {
        if (k < (int)to.workstations.size()) {
            to.workstations[k].push_back(to.workstations[i][j]);
            to.workstations[i].erase(to.workstations[i].begin() + j);
            if (to.workstations[i].empty()) to.workstations.erase(to.workstations.begin() + i);
        } else {
            vector<int> newWst; newWst.push_back(to.workstations[i][j]);
            to.workstations.push_back(newWst);
            to.workstations[i].erase(to.workstations[i].begin() + j);
        }
    } else {
        int t = cand.dstTaskIdx;
        to.workstations[i].push_back(to.workstations[k][t]);
        to.workstations[k].push_back(to.workstations[i][j]);
        to.workstations[i].erase(to.workstations[i].begin() + j);
        to.workstations[k].erase(to.workstations[k].begin() + t);
    }
    return to;
}

vector<CandidateMove> buildCandidates(const solution& sol) {
    int W = (int)sol.workstations.size();
    vector<CandidateMove> candidates;
    for (int i = 0; i < W; i++) {
        for (int j = 0; j < (int)sol.workstations[i].size(); j++) {
            for (int k = 0; k <= W; k++) {
                if (k == i) continue;
                if (k < i && (int)sol.workstations[i].size() == 1
                    && (int)sol.workstations[k].size() == 1) continue;
                if (k == W && (int)sol.workstations[i].size() <= 1) continue;
                candidates.push_back({i, j, k, -1});
            }
        }
    }
    for (int i = 0; i < W; i++) {
        for (int j = 0; j < (int)sol.workstations[i].size(); j++) {
            for (int k = i+1; k < W; k++) {
                for (int t = 0; t < (int)sol.workstations[k].size(); t++) {
                    if ((int)sol.workstations[i].size() == 1
                        && (int)sol.workstations[k].size() == 1) continue;
                    candidates.push_back({i, j, k, t});
                }
            }
        }
    }
    return candidates;
}

void tabooSearch() {
    solution bestRes = curRes;
    solution current = curRes;
    vector<TabuEntry> tabuList;
    int noImproveCount = 0;

    for (int iter = 0; iter < TS_MAX_ITER; iter++) {
        vector<CandidateMove> candidates = buildCandidates(current);
        if (candidates.empty()) break;

        // ===== Parallel evaluation =====
        unsigned int numThreads = std::thread::hardware_concurrency();
        if (numThreads == 0) numThreads = 12u;

        vector<vector<pair<solution, int>>> threadResults(numThreads);

        auto evalChunk = [&](size_t start, size_t end, unsigned int tid) {
            for (size_t idx = start; idx < end; idx++) {
                solution next = applyMove(current, candidates[idx]);
                if (validSolution(&next)) {
                    calSolutionStat(&next);
                    threadResults[tid].push_back({std::move(next), (int)idx});
                }
            }
        };

        size_t total     = candidates.size();
        size_t chunkSize = (total + numThreads - 1) / numThreads;
        vector<thread> threads;
        for (unsigned int th = 0; th < numThreads; ++th) {
            size_t start = th * chunkSize;
            size_t end   = min(start + chunkSize, total);
            if (start >= end) break;
            threads.emplace_back(evalChunk, start, end, th);
        }
        for (auto& t : threads) t.join();

        // ===== Merge: pick best non-tabu (or aspiration) =====
        solution* bestNeighbor = nullptr;
        int        bestCandIdx = -1;
        bool       foundNonTabu = false;

        for (unsigned int th = 0; th < numThreads; ++th) {
            for (auto& [nbr, cidx] : threadResults[th]) {
                bool tabu       = isTabu(candidates[cidx], current, tabuList, iter);
                bool aspiration = cmpSolution(nbr, bestRes);

                if (tabu && !aspiration) continue;

                if (bestNeighbor == nullptr || cmpSolution(nbr, *bestNeighbor)
                    || (!foundNonTabu && aspiration)) {
                    static solution holder;
                    holder        = nbr;
                    bestNeighbor  = &holder;
                    bestCandIdx   = cidx;
                    foundNonTabu  = !tabu;
                }

                if (cmpSolution(nbr, finalRes)) finalRes = nbr;
            }
        }

        if (bestNeighbor == nullptr || bestCandIdx == -1) break;

        addTabu(candidates[bestCandIdx], current, tabuList, iter);
        current = *bestNeighbor;

        if (cmpSolution(current, bestRes)) {
            bestRes = current;
            noImproveCount = 0;
        } else {
            noImproveCount++;
        }

        if (noImproveCount >= TS_NO_IMPROVE) {
            current = bestRes;
            tabuList.clear();
            noImproveCount = 0;
        }
    }

    if (cmpSolution(bestRes, finalRes)) finalRes = bestRes;
}

// ===== Top-level =====

solution TSforALBP() {
    solution best;
    for (int t = 1; t <= TS_REPEAT; t++) {
        findSolution();
        tabooSearch();
        if (t == 1) best = finalRes;
        else if (cmpSolution(finalRes, best)) best = finalRes;
    }
    return best;
}

int main() {
    auto wall0 = chrono::steady_clock::now();
    srand(time(NULL));
    readInput();
    printSolution(TSforALBP());
    auto wall1 = chrono::steady_clock::now();
    cout << fixed << setprecision(3)
         << "Wall time : " << chrono::duration<double>(wall1 - wall0).count() << "s" << endl;
    return 0;
}
